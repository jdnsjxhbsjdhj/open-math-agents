import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
  private theorem rankNinePacked7V6component_52Block0 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],175,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 395 0x30303033db2fdbce729bdecb4f50de9f9bca7031d8a06dc048e1a0006770119acc48af11e8ef38c9b1fdaadb7a90317c006b30489030200892fef84b9bd3df1f6eedf14d0d2a4f50314cd06852e0006670102030203000006001602cf014b999dfb9d78f58cc1b11988b4d3df018fe383e4bb2ff6abf6e9051bc706c504852100064a01269e969fbb10b1c0b287428a98e7e905bb95bbad3793edf18f0516a2069d03ff030200894ed0fdb08f21d9c882ab1a9aff90850b9dedabb903dfa4b9930513c305f103f54400054e010301000601010c7f0102e8a0d687a501dfd7a998f9788af282b703d2fbc6d2bf038df3a1ee9302ebaf8fbbfd02a6a6ead7d10283e2d8a5bb081685069903fe0302008903a2a4eba19169e999d5e502b6e6a8b9ab039cdde28fe301ced2b7f5c767cce2e8b9039bcfc6d98d02b4c9f1cbff0813a905ed03f46f000e430103032cf2d98187139eefa58302f0a790f5ad02afdbbbc6a506b4fab7817ae2b0a78f02e3bd9c87ab03d7ead1f7b90812de05e103ef030200893900150101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block1 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨163,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 406 0x30302e1a98f9502849195bd75e3858704d283cd8703c3d5bcd1052bcc07ed04b52100061f01030301c4a1b5a98d01ede1aba1f701fbcbfd9fc50323c107b219000649010da7f9e8cd169a94e6bf2af7dfa9b503209307a304ac030200891a000a02b3010293c1b7ff04d5f3c9db5beb92d505f78cd2c901fd849bc30521d3079904a31f00060284012fdabdd59102e9aba6efd50299859e9dfb29b4a39af378b98cfac702e6e8e98bc9289384a8ed0296c2e0b9ef081e93078604a103020089000000000303019db0ff96f702e8a883def334baffdcfd01bcd5d7acb50280e383949102a2e9d987ff02e6f784efdb0388fddae3c9081a8c06df049b0302008901dbeeb9cb9b2091f5e6c702eb83b5fbc901e0ddc5fda1019bcacdfe8d798191fec333ee99ffaf11a4ddffe50816f006af049103020089129284f9df1bf5809ff51f95fed7a703158a0692048703020089020306d8adddfd039782a9dab102bcc8f5e2df26e6d2cc970187d68df3bb03a3eeb8b9d52d9cd9fbe902c9b584c28308139405fd04820302008903030284002b0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block2 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 413 0xaa7e3f69906dde1da9908eaf6d8ff0bd1e882870d85a0d6cb0ddefd80ed0f92b5d5b10fec91ffd30835ef08c404c82f0006250103ffe8f28172cf888f039efe8589029acae1e304c6f9dedd052da1088004bc1f0006720101a594c0f9029293abcf5bb18ec503268207c904b415000501e401bed3c1c104d6eb97e502f7f093ab05e2f782f70483fbfebd0522f707aa04a9030200890697bec0c50dccbcacb10eead1a98310bdc2cf9b11a6fba2a711dbd7cbed12c5909ef912f9ecc8bf0821c3079c04a852000601c90102b6f9add2a902aec6dd888d02eefebab8a302c19de1aa8b64ecf4adaf0381d5bedaa101a5a4d1ddc5378c9b9f97081b8c06ef04a20302008901c1a0fcadb552e9c7caa901cbfec5f49756b3b5b79f1bcded98e301cfc8b3e18d0194e2ebc2d102c8ddb28afb0817e006be04970302008932c583f3e125f4f78dcb0cd1d2af990315f106a0048e03020089020302f5dad0d7f301e18780f1e703abb4a8aba1038aaffa94c902f9ede3899d018ebc8db98b7df9f6addf02d8e9b4f2c50813f2068c048903020089030301c9002f0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block3 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],151,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 201 0x20302e6c6dbad013ec6098404d90e00053e019dca80b104a88eb1a502e4c3f28f04edb0c9df03a9e68ac90538e108e104d20302008923000901010302cec9c6b30123aa07b404b10303008903034489c2c2b164cdb3e79516d8c0ebbb74efacb9c726fab9bded051cc6078604ac030200895bfcf5a5ad4da3acaaa14ae9e095df45f6c7ecdb43bcfbd89905198306d404a15700062801020311c0f39abb458ea0f2ef35e0b684811784e0a6a507d6f5b7b70514fb06a0049203020089030303032a00390101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block4 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨139,1,true⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 212 0x1eec0cfeb01a6fc9581018f9081b3033cec098804e0030200891a00060601020303030303729fea8d8f01c7e0adb7a50385f6a3a2f70323ae07d10302008925848ef8e91cc1b4f5f329eb9c97f1031fc607b504be36000a780103032cc6f4aeef1fc2ac9ce52bebc4a3f7031ecd07a604b9030200890df8e5e6f327fdd890910da9f2dadb031ae906f204ae03020089020302032fdcd587852389cda2c71eedf5abdd0316bc06bd049f03020089030303032a84d3fec92296f7f49333dd8abad10312b7068a0495030200897200350101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block5 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨139,1,false⟩],141,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block4 (.nil))
      27 157 0x303020301a7dea3c6bf01a3f0e2a28536d0a0e0d703438609ad1a00065a01030303030203030301b0cce9f19501bacb8093bf01bdf587c9cd03308008cc03020089030379cbe298db02afefa1a58901e8fae0dae3032bbb08bb0302008955de81c1ff1cca80c0d501958c9ccff70326e5089c030200890203020316a887c4fd21e2e0b7df18b6a4b8a503229a07f204e7030200897600330101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block6 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],139,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 262 0x3030303020301c5a7d78101448309b504ea0303008901cedf9cf102dba1b6a903d7a2bcd373e0bce301efe1c38d053dde099104e303020089390005010105600174aedb0126b607dd04c103030089030320ade08fdd0def84cff157ba8eb0df04cfd6effb4e9ae0d0e9051f8607ad04bb0302008924e8d6e28955b881b28d34f48885b36ddfd6da8f4d9bddadb5051b9c06f904b00302008903035a0006310133e58dfd82bf01a589d994fedb01b7fabb83d3b501dddbfee0fce901f0cce0cfd1c30514fe06b5030200890203030303033100163e010303030330b7daa3d350b2c58ec76cf4f88ae11ae69784ed37a8ca81870512d906900498030200892800410101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block7 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 222 0x62801020301f3fd9de501479209d104f4030300890285c7d89f0140c809ab04ec03030089220009010103048b98bfa901289707f304ca03030089030327c8a4f6d720d5f0b0d331edc2f7dd549ce885f165b4baccfb0520bc07c204c40302008974a285bfbb74bad2cd874dcfdba7c974c6f993ed4ddc81eeaf051cbb078d04b9570006280102035a8788a9ed02b9e5bfa11e82adb8cf5593bdabab70dc85a4d90517eb06d604a903020089030303031bcde4fbe17df5df8ea50999f6fecb29fccaafb73aadf487ed0513c706a204a00302008902035000490101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_52Block8 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,true⟩],141,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 572 0x1a3bfc3850158e40ab705850303008902030bcdd6c28101aeb98ea503ef9cebab0bb69fe2b308f0e4a5b701a589ceb90bb1c882bd03e5edabbf0849b109e404fa030200890c9ce6d6bf08febab29b0489ccf29501f2f6ac8d07afa4a0890a8dbb9a8702bab6e0830598cdda810842cc09be04f274000670010484c8aaad0137fa08f204e603030e00055e01cc81aec9019ce0a0c301e5dfd7c1032f8008b504dd030200890197f1a0d7012b97089304d20303008901b2be9add02e8a5cff10ae7f2c89f63f2ea870ba4bfd9fb08e3bfe2b503e1bff3a901a0bffbe30829b9088304d057000601c60101dfe7a0a1fb04bea6eec701b5a2d89ba901cbd2d4b78101d6ead2c4ed3cb69db3e347ce9bc1cf01ed9acee0c50821bf07d104ca030200894a988ec4cf01e1d0a898eb18ddafc1c501d19288c2bd02adacb582f9089f8feb9764b9bcabd30192c6d2cbf1081dae079b04bf6b00051a01dcb8bf8311fcdcd58105fef49cab031b8706fa04b415000561010302accfb08fd901e9fddbbedd02d9c5e087f303cf9bb9bb01c8d4f1969f7397a082d102b89cf5dfb501e2dfa4cbe70818cb06e304af36000660015c8ba4e9b34c84f791df1ed98ca3914481e0a5f516d5f5b7a70515d806c204a70302008902c3f7b291ed01f9bae1e6c102ee8eedb8cf0287c2caf3b701d49cb9d0eb02fc96d6c5c502c8f0c5a2f96dd0978bd308149606ae04a603020089030365d4f9a09d7a99d1a2b121f1d38adf0184bbfda3bb2c93ff8be905119f0682049a03020089018500470101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block9 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],129,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block8 (.nil))
      37 244 0x1ccf0b8a3017ddc0bd705a20303008901df8ebee1016ec40bab0598030300890303020301ae9d9795a3018eac89cde101d7fe86fccb0358950acc030200894cc5d3a99d19c1f18ddf5ffccae1f50352f10ab35300065b01030303030203030301999a82e9b7028280d5c0bd02a4f89bddbf033bab09c71f000654010189b8abced1028393a9ba9b02abdca8de890335de09b40302008970e582a3cd0287ddfddbef57f4d4c9a5032ff9099103020089020302030285cfc0dbab579ac09eb90197debdb693032aa408e30302008903030303168695cff712828ad7fd1babb597ff0325a608c60595030200897000470101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block10 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨109,1,true⟩,⟨211,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 497 0x2ebfab7a6cb79a8e7e29928b8a2cbb303229b07e515000703a501cce3c2d59f9103b9f7b586f6f56ef6c0f1dfdb01c1b0fbc1d9c303f0c1ae9fe2e7038296b298db8901a5c0ba8acbcd3795be83c3ef0820ba07d73a0007690183b5febad3fb04a2b7c0bcc701a5a2a78d8da97af18fb9daed65d8c3d081cf051e8807c324000501d201ddb1e3efd1e501fcaca7a783d90281c0dd9af6d750d6bebfdf9f028be9c982dcd355eaf4b3d29d0290fdfef6cfd15affaaa7c59b081cd007bf390006510101add0e5bff1f52eb7c6f8fdc901bcb9a1e0bfe750e1d7cdf6e31af5f2c4d2a10519cf07a00302008946fbadb3c339bfd9ea82af42febef48fc155fc8988a9e55fbaee92b6f70518bd079603020089030302030286a2c6aad08102ffde9b9bb48502aabb86f8efcb038be6b0e093f37ff4deb3e6d702b6c39cbdcfb92ad1ca91a29d01e1a0889b8aff08169f06fe030200890189e7e0f5a0dd1cbdb1ecaad12df7f5d1e09f50ecfd9ccbbb62a7c18281890515e306f803020089138389ee9f8f02f9deeabeafab06abd8cfb58504cd8dcb87cabd04ad8cdae6b7b901d9dab998d09701b9d9c8f7bd9303ed8afaa491b10814f106f5030200890203020301a8f9e8c3e7d348b49ac1d0ff0187a291f6d6f11891b3c0c5d556ffaaf5cbc70511e506cc0302008902a6003b0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block11 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨109,1,true⟩,⟨181,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 242 0x30301d3b4ad83af01ba8892ca813e82dbc3ab03358c0985180006510104daa0cee578deb1dee7289fbb9fcd03308a08f30302008901d785ddff9947d79faab317f2b58e91032af408d22d00087f0102f9e0c092837df5c0868102bc87eedfd30325eb08a61600064401030323becbfffdd322ae8baccfa138c1e7e88feb0321af088b1900064201030303030203020309ac989b8cc71cffd0c1cafd09d59aeb98ff0319f707c51f00063e0111e1b598e1e93ae6cdd2d5e313ccef9bc7a10318ac07bb03020089020302030303349f8f8f86db2ed2f99eeab92ce49ccee1830314ac078c0302008903033e00510101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block12 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨109,1,true⟩],141,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block11 (.cons rankNinePacked7V6component_52Block10 (.nil)))
      44 560 0x1a6a399cb0167b90ba105a703030e000501f401dac8f29d04a1e5deb50585b494c10355c00ac7059b0303008907fb929e9509edbd8ef906b4e595f301e99ac9eb0ae6d2c7ab09d3dff4a907adfacea5069b87fba3084dcc0a9e0593480007038b018c84f1c101419809cc058603030089030301f5a286ed0132a808e604f1030300890ca8cca0930797c9c3dd0cffd886bd02fbc3bda50ba4d792ab08e3d2808503e1c7dbb901a0c2c9930830a508d504ef500006018a010cedfdeb8107bcedb6dd04a4d4ceab04b3c3930bd4a7bbcf0acc9f98e908bc8ed39d07b486b0b7082783089f04e903020089168bf799d107aed2b39b1fe4faaf89031fc207c104d2480005620103029bbd98f29301d3ecdeffcf02b1aaa2b38101db918ceac901b084c286ad02b8ced09dfb028dc285b9df59ebacbdf5081cd307a804cc37000660016ce6b3cee10f99c2dd856dccfebacb4eb3ae94d73ee6c681dd0519a3078504c40302008902accdcebabf01b0af8cc7b36499efbe9502cbb3dff6950298d0a1f08101ff9ec2ecf701ccbb84e6e301b389a5e3d90817c006ef04c25a00064a010ffaf3eaaf17ddee819305a8fbf8e556dfbeb18144aacca8d305148c06bf04b6030200895a85f5c2994994f4bfdd6ed7c1bdf340dcb3febf669f80fcd505138706ad04b203020089030302030198b780a9e301aec5c8aadf01b29da9d5c902b6c7ffd6a901b9ccecab9d02ba9fe1819301bda4cdd68702bdf7c2abfd0810cb068704a803020089018700550101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block13 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 334 0x303030304000501cc01beadc5c0c903ddeb9fb6c56a8f9795c302beccd8858f03a8ebb8bcf5056d800be40302008919f0f18e970b8be7aad301adffd38ded03d9a2b8f101a6cd8e9c8b0566bc0bc80302008949000901010302e095e6a9bd04ba8efddc9975b1f7b8bf0381d4b6c1bb0487e5d685f90549ae0ad02300074e01eb95c6c3b303f5aed890df798797c19104babba0f7b501be93e0a7e70542b70abb2100052601839fadf5e74aaca5abd301818ab9fccd01eec6e39ec102a5a4f7efbb053ba40a942100062a01020302b3e690e9b920c2aff7c502cec2d1a0ab01f2e1b0faaf04a0e1d2a3950534a309e0030200890303030306adf8acd5048dd0b9c7d101f69288e38f03a39dc996e3018bdf98b2a1052e8e09c103020089020303032088c98dc5058ce5d3e90ad898af9715eefde5f31bbab0c1a10527b6098d05c5030200897a004d0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block14 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],129,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block13 (.cons rankNinePacked7V6component_52Block12 (.nil)))
      40 254 0x30301affac5e30176c60be905ba030300890000030302033682c7d1f901a2ebf1e4e37ed9bdc6a90366dd0bb80302008914bfeacfaf019d95d4c9c534b1f1c3970360c90b9c4600065a0105750103030322e9c2c9f50bcdebc3a701b5dab396fd0345920aa8180006540101f294878e8b02888793c0995882b195b3033ecd0a9403020089019b9eee9eff0194f599e38501f3fcf2d2b70337ef09ee3100063b0102030188a3c5dfd12db6c1f59b78c7e382f10331a209bc03020089030303030284dac59ebd56f3c1dfbf01fae788f885032bba099d030200890203089ca3f88d1589bcd08f19adefc2e50326f208f805b70302008955004d0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block15 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],111,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block9 (.cons rankNinePacked7V6component_52Block7 (.cons rankNinePacked7V6component_52Block6 (.cons rankNinePacked7V6component_52Block5 (.cons rankNinePacked7V6component_52Block3 (.cons rankNinePacked7V6component_52Block2 (.cons rankNinePacked7V6component_52Block1 (.cons rankNinePacked7V6component_52Block0 (.nil)))))))))
      37 176 0x203020305000207000801010343f4bfc2a70181c985918b74b3efbedd5a89c49a814cf4aec7d3051eb606f004962200064d017cd2adc3b94a9187fddd018a9bd9afd379b0cceddf28baeef9f50518cb06c504910302008908f3f5a6c55bd2e8c2b969b7fbdcb7018582a290b30192e7b5aab10515c7069704860302008903030203018ab696c6eb3ba9c0c2f7019da7d6b8e913e395c0fd75e1abb6ef05128605e703f8030200897500470101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_52Block16 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,true⟩],181,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 746 0x1938badb10139fa09ac058903030089019a86ad9b018e8bd8e701e4ecb1890392ade1cd03e98eb9ef0535a0098604fd30000701c901c2d6c6d2f3098ca7ecc4df0dd2a191a4d106c8e99df0e903848da496f50b8ee2c2d0db07ca86c8f6e70fd4dbe7b0cd082fdb08ef3400050295018396cb98c710d2abe6e9e301abdceeb2ed01e9ce8680850cc19ec39cc107b4aef0b4ef128bffadd1ab0cff8fdae9d9082aca0833000503bf01018399d0d3bb2bddf09be901958b93eba30327ca08b0160006028f010593e8bbe39108d7b9edb1d510e9c1acdcbb0582c89bfcb30ab9a2c698f70d94cfdba79912cbaa85c3dd15a6d79ad1ff0825c608a2350006028e01019998dacf8501addefda59901db99ddca976fd6c9a0ff39f4ff8cb3019d91a9c5fd67afdfb1b101cacc89eafb0822e4088b04fb030236001a03be01030301e0e4dbf302ce8799bf09a0a4b39109b8c8c0e909c4dac7d5038ae1bbdb0396f3c2c709dcfed5ad0829a608bd04f40302008904b0b6aaf707e490b7e301bae7b8fd0bb3c692b502cc85bda1058a9d93cf0a86ccc0ab0cc4e496d908249a088104e80302008924d4deb7fb0c9c9fbda91fe7ad91e30321ad07dc04dd03020089020301b1a4be908121a1e88fc5019ee1dff18b01e2b6df87b36ee0edf0f734f5f5a5d901eca0e5d2bd01b2b5ed879f081ea907c304d801b800065c014ecbfbbdab03fbf4afb71a99a994b946d492debd5cf1c7c3bf051adf079f04cf030200896baea6f2955afaadfaa923e4e2a68701abfbdbb6ef01f08797ffa374e68fe2cd01b8f1ccab813dd0c48eab0818ef078804ce5600064a013099e0e0a554c5dbc7d91088caf5b766dbd8fbb3229ec8a9910515a206d704c1030200896481c6dcf33b9aa7a69f21ab97c9d16080b785b54691a7a8e705149506c404bd03020089030302030bd3f7b7c3b950e9e1eeaebd01b4e9bfb1ea9373b4d789e3ff01d7b4b4cd9fd50511c7069d030200890c88f1c905968c8d01dcd9af0310eb069a04b303030089018c003f0101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block17 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,true⟩,⟨139,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 233 0x30302034ffe8dd4fb5f90ce8b896496e3c7e3036cdb0be2030200895e9c9befe566bce4deb701b0a5d8bcbd0366990bc63100080192010303020303034686b797ef17ace7dda55bed82a1d70349950ace1a0006520139e7fdbcf969f89bb6d379fdd089f10342a00ab903020089018cc1b3ff95018adaa6e1c72e9e8cf5ed033b900a932e00063c0102031fb288b6e301d1e6c3e9e1028da2d7d08b03349109df030200890303030301a1bc9dbebf019ed8ce95b534f2efb1e7032dfe09bf03020089020303030cb6e5b18f15bcfce4850fe9d78b970327a9098b05c4030200895800470101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block18 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 314 0x2030e890cfb008203030a000501af01031daa09f2008202bfaebe909d01cbf0a0b1f16aba94dadf02fcd4a5d8fb029b9e9a81e9056cb80bf2030200892d000601010501a0019295aecff70481e9a09c935bb1e4effd02e49cdda09103e8d299b89b054dd10af72100064d0101a0cab78c91038bd7cbaef501f499a5f1db04819e95c0a702e9dff0838d0546a60ae1030200891ce091f4cd62f8b5bde109cadba6ef03b599e7cbcb02dbec8db4d9053ede0aba470006290102030290879cb18b16cfd3f4f75ad7dee5d901e2e7f4c79d02a6efffb7ff0537a90a84030200890303030302c3cbd5e18702d0b7cdecc36beec7a0ad02d6edc9f2a172a4c3a68b0530e609e40302008902030303030325bdc2ebb720b48187f31fc7e0e1fd1defa096911d82fff09b0528bf09a105d2030200897a00510101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block19 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨103,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block18 (.cons rankNinePacked7V6component_52Block17 (.cons rankNinePacked7V6component_52Block16 (.nil))))
      26 280 0x203030300092b0104a882a79902efa9c6b505dccb91d7030182aa0d8506801700083f0102030203060006000c060105290182020314a00cd0008202cbada3c303bea580af03f7e0eee5030180b80cc605da0303008924000e01c201030302ddd9f7e1017dba0c9505c803030089000001c2b99795016dbc0bcb05b403030089020305cacd84b908a1b9cd9d05a4b2d88b01a8a9bbf309cceff1cf08cdedcac906cfe8fcbd05d0e6d5b7085abe0aee05a80302008905f3bcaa970486d9fea301fbe9b8dd09ecbefc8508bac9a38107e1ceb6bf06afd8ddbb05d6ddf0f908528e0ac405a00188000626010190d7d09903dbd1e1cd01d18aec9b019ec5f5ef02f6c7f4f50544ff09f005920302008903032600310101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block20 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,true⟩],201,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 619 0x43b6b394e116bce6b1cb07bef7bb99032f9a099314000604d5010b8795fdd4d30cf3b0d3e6bf03d7dcd4c6f110e5caa4c08904a6baf1a29507c9f6a5a0bb0e90ed8d9d8711b4a8c19bad082ce4098335000601f101069cd6cac6f163929a88d504a49dcab0fb04d6b296b5c701c7bbb291ed0529be08eb0302008906effc81f5ef0bc4c2f684cb02a5a9aba7a510d887b4aa9d03ec96a7ac9907b8ede9ccf70ed29cee8eb3129ef4b0af910827c008e60302008919f08b86ff01a2c2dad9db08d083d7d5568d96c3cd7cebdff9c901909b84d4c701b6f9ce8ac301caa8f2e5c108258508cf05a1030200890196001403860101c1a6d89b012bbf08e9059503030089020309a5a497a907a2a2eecd0ae1e3f2c303f6b6ecfb06a0e29a9f07b5f7f0f109e0a39e950af5b8f4e70827c408cb058f4100065e011fb0d18ca346cbeca08f0abaf0aee13299ace4854688cafed70522ef08a205860302008907aaedebfd25dbccd1d1538ebef6bf018fd2acd2a701adf4a3c09b01bd859ef79501dba795e58901eab8919c830820b70888058458000636011395a8a5b9011bdd07d104f60303008947bbf0c3ab1ed0c2c1b7359484b4b90a9aebc0bd20deadb3bf051aa607bb04f2030200890303020356a2a0f3b901ebc685dcfd79b6a998d301f7a288bedb01ab97cae6bf018592abfab13987eea2951382cfb6870816f1078e04e7030200894dcd8390f521a181abe958c4c093a70b8b80b9a342aebfa0e10515d1078404e40302008976b7a9f7d70183f3acb89327bd8dfd9d69cacde4d5018ad1add8b10d94afa9df2e9b8f9dbb01ccdeedbfe90813e706f204e2030200890203020301cd00370101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block21 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,true⟩],183,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block20 (.nil))
      21 677 0x1c9d3ca870145b60aab05b803030089030307d4dc81f4ab03a4a7b7d6b702c6f480d1b901caafb7a091018c8d92c7bd6cfc809b932ed9dbc2bf0fc8c99695083e9b0a90030200890bf88d8ca5bf0ea681a5bb9b09aaecc1c5d50889b8f9e28d0fbcfbb28689038ea495ecc70ac1e6ce90c30e9bc7eaa2c10837c209ea030200896faaedcbb301f486a3e19102a0a4e0bddb0333cd09c80197000602cc0109b7d0eeef8906c4a3bc85ad0ee1f48a8ac308a7d9efe3eb0de68fcebccf10c5aabde98104ccdac4e9c507abf5b495f70830fa09b835000702cc01aad99c93e31193d5cfcf02e69eb38ba10288b1f0f4c504ddbcceb097052dad099e0302008906d1e88ff39d02ec9aabb1b108a9e0b7dbff09c2d5c0b4c779b3b990bb0f809bccdf9506b6f9c5bb890292a8c1e983082b97099959000601ec0101bd969291ad19d2beeb813f87b0db8f70f8c8c5f70189f194bbab0196adbab68501afa686abb901bbe2aca6930826d308f405b634002602cc0103030edde5ecf1890fe3d3a7c1cd04f4cccefb830cc0caf2efcb10a6ca84e9ef01d1c49aa98105b7c3aca3a507aac2f5a0b70835ec09d70302008976ff91f2f50192aad3b6a702868ee1b28d03328609b50302008902030fbcd0bee48f0488a1d4a7ab0b92f28eff8508ceaee98dfd07ac8d9695b90fd8ffa3e5d70eb6ddd0ed9304e7c9f0a4b1082fbd09a6018c0006610102c6ccaac7c519d7a3e8f902f7c4e5959702939de2f5d304f18ba4a1f1052bfe098c0302008909ebf5f5c49b0f82ecf5b5e703a3fcd1ec8906c497e2b4e111cea8b5aecd0dd9add4968305efb891e4ef01fabdb0cca50829f1098803020089030336fcda95eb0189eccbf5f70197d4c9c5f924def09cd101b3a4c4e5fd32c6edecd301c18cc2b5ff40aeebbcd50825bd08e305af03020089019800270101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block22 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩,⟨149,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 145 0x3030303000738010da50bd904000612010fc00bc200820203138e0b9700820e00061c01178609fa00820600060e0118f808df00820203030303030203020301f5f7b3f2f503f6c6bcace951fd91a6a704f6ee80c9e301d2a4d5c3a1052bbc09e2030200891185e1dfb91cddfa82fd16acd0d7d309c9fe80ff0398d4d5d5052ac609d905f4030200895a00450101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block23 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩,⟨139,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 89 0x8080103030200054e018202030ca40bca00820900061e01119e0b8e00820600060e0113c90aea008202030303030b00050201020303030fb2afd5a70be692888d11a28aafaf032bdf0a800686030200891e003f0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_52Block24 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩,⟨137,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 100 0x3030200080e01060601055601820100061c010fe20b9900820600060e0112990af5008202030303030b000502010203178308fd0082030310efebd18514affbc7b924a5adf0d7169083c2d32685b5ebf1052cb00a8a068a030200892e003f0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block25 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block24 (.cons rankNinePacked7V6component_52Block23 (.cons rankNinePacked7V6component_52Block22 (.cons rankNinePacked7V6component_52Block21 (.nil)))))
      35 169 0x203020306f6a0879706bdd4afb30294c6e591036b880c8305de1a0006120102e1fbd7cd0159f90ba305cf03030e0006600102031bd908870082030301efe0e2b39f01a6cb92b3b537c3dbbbe70342ab0aba030200891893e38fa301bfe4f6c8e13ff6fcedcb033b990a93030200890203020301dce3e388c501ada1c1c3f7019db68bd7dd03349a09df03020089030303030785e3d1012e8609c005c5030300896f00430101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block26 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],129,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block25 (.nil))
      30 96 0x400062801055201820100060e010def0b94008202030303030b00050201020313a90ab4008203030203148b0aa6008219cafbf98f17c4dde5ab25eeb2f18516c1cedbb924eba3e793052ae40a900695030200893600390101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block27 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],99,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block26 (.nil))
      37 253 0x6018c014bebf1adcb02e582a8d719a3fb8f9959f7fce9f146a1ecdc9d08b6d3dab35ce0e5c2df1ef5ccc0f50828b50abf06d72f0006450102030303060002030800085b0120c8bed4810dfabfb6a52fc2f696eb37ce88c7b304d3bfe7b75996bfa7f9269bf6c7fd0cded297ff082ecf0adf06c72f001201970102030203060006000c160102030200080e010606010000000004000612010dd70afd008202030ed20aed008203030203020310dc0ac918000508019a0abf0082020311ab0aba008211ddb7bdd319f19ddeff5b9faea9f132b1f083895dfba5dfd573e080cdfb1fa98ccac7358de7b8ed082c910aa4069d030200894000470101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block28 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],81,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block19 (.cons rankNinePacked7V6component_52Block15 (.cons rankNinePacked7V6component_52Block14 (.nil))))
      42 420 0x2030303000c1201060c010506010303050002030203060002030db50d8b0082020313e50ce60082020315dc0cda008202031da60a9b0082020307f7b1aacbe508878884949906a1f8839df703f0b882809f02d7d881b1b3028ba88189fd72c880bb9126988093db0870b70bfb0302008909fc83c1fddb0adbc98c81a7078ab5ccc0c909e0af8fc2a10b8babf1838d068f9bd081c307ba98b1c2af02be8890c0e50869d90bdf01980006280102f1c7bdaed50cc6beecc903cfbae9ebc702d8babfd5c3029cfaaacac1055cf50bb322000677011ed7949acd56bfb0d6ef1ceabaf2a503539d0b92030200890286e1d597cf0291c3eef7eb57cb9cb2c50296f4fbe7f95cfca9a2d3054e860aec0302008907cce7c1a5b101ad83c1bb950bb6b6bc98bb0789a7e8a7c304f2e0beaf8703e7bce9b2e901d0f5bfbaad45d1eabe8f084bd60ae503020089030333fb99fc870688c981948309a6d6dcd9ad0dcee981b5e50282edd5dc81038cf29ef38f05a0fbb1a1ab06aafffab8b90844c30ad00302008904e3f5a907c7c6f0ed02c2c2a5cf033d930aa905cc0303008901c800510101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block29 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,true⟩],195,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 690 0x303069ca68ff505a7c887b905948ddbaf0884ebcbff04ed99839b07f1b19ff504d9ded79107ddf6f3eb083aa20a8905c103020089018accf693f701ffb0ae95fd55908fb1ff03338a09c203024d000501f901ccf48afb8d03a0faf2b4e102c4a6d8feaf0da89cb2c487018afea691cb0ccbc8998dd52eaa8cdb990beef3ffd7a30830bb09b2330007039901eaacdddaa702fbb4d480a378e49f9e8d0383f8cf93a10181a89ab18b052cf209980302008905fef6fa93b107eed2aaaca50896cc9d85e30ee2e8d4fcb308e6c082b8df0f8ae2c7d5f1098eb9f5929d0fb2dcbaafaf082adf09935a000601930177d9e5ebb94fa8b1908d27f3a1f993768ad1f9bb019d96a9f9cf4ed5c2e2c175e19ae2d527a0b3cbc70826a108ee05b303020089340018039d0101b59a9d8d012f88099605a703030089020307b7e5b6b504dab6f7d7068391f2fd049e9b8bef08d4c7e9c905c6f6879509fda2e4ef06efd182bb082ae408f805a14100065b0138cefedba52db498d0d92bc587cef727e6e5cbb325f7d4c9d10525de08cd0597030200896dd0c8e4c3018ef5fcd4876f94d2dde9018fb7aad1e92fd1fef1ad6fd680dbcb0ff0d4fb8f4ff4d6e5ad08238c08b205955500064a012da6d395b313b591addf0f8cf1879106bcb0b9f502949093a7051e8107f80587030200892ac0ae9e9d40ddc3f3b144b7dcec9f4bec8eddfb4fc6a7d6e9051cba07e1058203020089030302030186e2fea1f701839de7d6e30182d2a3f4f52c91cfde950181bb9cb1992bc68bfca70180efd8cfab2afac89ab90818e207b304f70302008913d0a694ab21a0d2fca706c5b7b1b92888e9b0a50dadcde5b70517b507a904f40302008932a199cac101f6dbcd8c8510e0b398eb01ebc680a693529ec4aed705cae6b2f972fdccf9cd26a9eefdef0815b7079504f30302008902030203020301e300410101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block30 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,true⟩,⟨181,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 91 0x53801940b84008203030203108c0aef00820203139d0ac7008202030203020316b6098900822300060e0118810887008202030303030302030ee5adbff70cf9a2ecc504a8b6a49703289409a905d8030200892800330101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block31 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block30 (.cons rankNinePacked7V6component_52Block29 (.nil)))
      32 183 0x3030280e9b3d50161ac0bdd05e3030300890303020311d20adf1a0006120113b60aca00820203168a09c4008203030203020318ff07e200821a00052c01c1b893e1c5019191fa8df9059e84c9cd97029f949fc5d35fdc8ac1f1052f9c09cf0302008902030303030304b886acf52c9890c1e901bdace4a722bba5c5a332faa1f5e1052797098d05cb030200894f00180101142e0104ddb083ad03a7c2acdb078aebd8ed03488e0acb05c8030300891a00130101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_52Block32 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block31 (.nil))
      33 146 0x6060106080103030200050183018202030bd40b90008202030ef00ae9008202030203108e0ad61900061201128f0ab90082020312bf0ab40c0006120114d209ea00820203159f09a7008203030203020316ab08ad0082249ad39a993aeea395bd3ed1c5ea83769ec8e6db46988b938f7a81ebbba149fbade7d57de58e8fe7082a8b09d205f1030200894d003f0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block33 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],141,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block32 (.nil))
      37 168 0x1e5c4a5ad014de90bd206880303008900000213000d0e0103030200060601050184018202030bf60b830082020302030d970af011000612010fb90ad3008202030fea0acd0c0006120112a60aa20082020312ec0a93008203030203020314bb09c60082020314ed09a1008236ab8a93df2c95a18db373c689c8a540c8f69ef57094919bc10187f9ded9e725b1b0b3eb3d96fdf2910829f409e505fb030200895600470101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block34 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],137,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block33 (.nil))
      27 116 0x1276010a5c0102030b820abd008225adaae09328a9b7c19f28e8e4a6e129e7bdf1e52aa6ead7a7052ca30aa7069e03022a00285f01020100070a01030303030400052d0182020303030306000502010203030302030cac0ab3008202030e8594f901298e09ff069a030300891d00330101000100
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block35 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,true⟩,⟨229,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 159 0x100e010606010501920182030200051c0109fd08fa0400050801b108f2008202030ac908ee00820203020302030cc108ba1700050801c308b6008202030cea08b00b00050801b80899008202030db4088f008203e8829cbce9f503bff0fed28be902dcad9bb1d0a70391a9fea3d8cf0195a5d4f0d9a302ade69b839d8d31e1f1d09de101caa2b7e2e1cb0803ae038302f50302008902035100430101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block36 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,true⟩],213,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block35 (.nil))
      32 434 0x20100070a0103030303000603b701820203030303030d9cb1c9c10cd6a4a4eb049ce1b6f9032895099c05d00302008921001c0391010203030302a79cb3dd012d9509b405c003030089049de3a9eb08c1ca81ad07d4e98fc506c3e7f7e505fba7abf505d78785fd058ec6ba8d04eaa69495082a80099705be430006360132e6a29bcb0123f408d705af030300893ea682e9c941d5f0d58d14e280f8c343ade7caef16b9f7eea505228708be05aa030200890303020361af87a5b348c185ece768a388e4f94ae7dbd7a901a7e78ed59d6ac9decfbb01c7c991cdaf018aabe1c7cd081dd2088c059e030200891ed3dddfcf0d91ccdfeb0a9bf4cac504b0c49ff901baec8ad3051c830881059b0302008901bea3b98e9d51c68698b10188e5cd8cef01898b9ca0871b97acddbb01c0aae394c552b6f3d1f91bbcfbf0d30819d307eb059901c500066101020321b69fd5b925ada086fd0b928ac79327a8e09fdf0d8dcadff5051594079e05850302008962bfaa9acf01d884dd898301c388dccaf504efe2e0dd019990dbced901e3a19885d7018494db90cb01cea597c7c90813f00795058303020089020361003d0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block37 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block36 (.nil))
      31 397 0x1004010000020359c8da9efb5aeeeafeff46d69aa9f102f7b2c3c11ea4f8ffd56998d6cd8b0a8ca8aac7558085f7fd081af7099106aa330006350105b684f9f538e5f6d0f92c96b1cd9745dbb097af12f7a7c5d3398beb93cd06a7e2c1f12cbca68feb081eb309ab06a02f0008280115ac8098fb0fc8e8c9ff168cc99c8123948ac08529d7eb92870523fc09d206902000061e01030313e6c2bbd31484abcda106d6e3ef8b03288d09e70684180006300102010009380129d59bb7a12083d29ac50df1debd8b1b9aedcc970988f9eedd052afe09df05f70302008924000c4a0102030200053a0182018bfb9383a766f8c5dad360e2e3bec558c5e0c3dd54b79f86a952affea7cf4ea1bcea9b4c9a9c8bc1082ac509d905f4310010740103030784bea3c107b8e5a3c507c1c18e9b07cd90f1e307d2f8e3c707d5ecdcb907dbd4ce9d07dec8c78f0845dd0b8205ec0302008907e4ab98cd0294e4869502cc8eb2ef0395f1c3e703bae38ca303cd9bf0c103f28db8fd0484c69d9b083d900ab405de030200896800390101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block38 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],193,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 295 0x22d1949bd92ac7b6a39d1bdb8c81c32ec2c7a6ff1fd69d85a50523f709af05fd2000093801a3d1a48301488c0b9a05f50303008934cec4b28307b3f3e6af34efccfec125e6dce5a51ea2a4d8d705298d09bf05e62f00064201054c01c491dba10134f809f805d20303008903030312000501860108e5edeeb937d0addb9d178cd5eee312c5b9f3df2ec1f5e5950527cc098f05c603020089240008018a01020303030303020302033da9b29fb5249af499d92bcdedd1d73ab3e0c1d341e6d9f9d1051ed2089d05a62a0006500135f0eef9db0cf9bec3c711fafaa8c91bfdf1f2cd20ffadd7cf051ac207fc05a103020089020302030303079de1e9f13b9685ade51cc9febd8b2df28aa9870fa683b8ad0514c707a5058b030200890303020352004d0101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block39 : (⟨[⟨3,6,true⟩,⟨7,2,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],61,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block28 (.cons rankNinePacked7V6component_52Block27 (.cons rankNinePacked7V6component_52Block34 (.cons rankNinePacked7V6component_52Block37 (.nil)))))
      25 332 0x802f1010601cb0105002a9bc2eef536ced0e69138d7938fab3bb7ebc6a33ce897e1df3dc0adefbd3ef0da8af93fc8f098d70807ea02c101da01b2330006018e01030305001e94d7b48f9b25deb793c7eb0a86f2bc85891f84c09699e50cca92b197f903acfbbed7832ae4f6fdedcb21c7e08bacd508078302ad01ce3b000b01e7010601e1010501db01080192010cb092a1ff5cc2c8ecab47faf1c6852cc5fd92fd1eebc2f9b917fea5ecd70aa3ebd39303b6cec6b1081d9a09e306de0302008900340007019c01039995f7cd04e0afe7a105c3fcdf8b033af70b9506b31600061101059999ad0140c80bb106aa030300890f000901011d670102030303060017f4b7968ffd2588fbe9a9b131d8f5aad7bf03f8adccef870cadd3f8b8bb10c8a78e9d9518fdcdb9e6c91d98a0cfcba30806bf02a101c9030200890303060002030203064a001c0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_52Block40 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 298 0x3030600030306000d24011120010a180106140103030200080283010802810107000dcf9ddcf5d507b7bcabe0c913a881bdeeb10d90a08cd9a506b9c18ba7e921dfda92dd0c92a4eca0c505fac3bb8bb90efed6dcdcf308e6f5abc7e714d7babdd5cf0ebfd98cc0c307e8fa8b8f8701d198d9f9fb0dc1ddec87e307a9fcbaf2d711ddc8dcabaf0bc5e7ab96a317b6acbda48b119ecb8c8eff0ac7ec8addc304b08ad9c8b710a0cfebd69f0a88eebac193138d81dc92cd0cf5a0aafdc145ddc8d3a912ce848bf69d0bf7a58ac4e105dfc3d9afd511d088ebbdbd0bb8a7baa8b114bcbadbf9eb0ea4d9aae4df01f596c8bac713fdbd8bddbb04e1c8b8f6f516e9eefc99e907cdfaa9b3a32726c307fc0302008900000104008101f9000609010303060300100101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block41 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 1011 0x50e01cd008203000901ce01fc01d100822d818daf36e7f9cb4ab5d283549cbe9f01859edbab018f85c7c701a2d39fff01acba8c9b4afa87a954e0f3c568aecbfd7295b89901a397d5a501acfec1c101c0cc99f901cab386950186ebfb9d0190d2e7b901a4a0bff101ae87ac8d12a2d3991c89bfb52fd797ed39be848901a4e4f59701aecbe1b301c299b9eb01cc80a687309bcd933a82b9af4dd091e757b6fe8301c2ddef9101ccc4dbad13abbde51d92aa810188b99b8f0192a087ab30e082b92709979f28c5030201bd000a2201070100061c01db01cc008252e6f39101089cdd27d103030089000000000303030301cb01c600820000000012ffe5a2b4d10a85e396d2b50c8389a8e9fd0389879d87e111fafbdfb0d50980f9d3ceb90afe9fe5e68102849dda83e507bff1e980d712b79a86fabb4395efb6830bbabe8dafe706bb88a5fcdb11b2b0c3f6bf13afd6d68e870ab5d4caabeb04b1b59ff4e30fa8ddbdeec711a683d0868f08ac81c4a3f303accbdcf0e70ea3f3faeacb10a19a8d829307a798819ff70ce2ec909ce903e8ea84bacd05e69096d29510ddb8b4cbf90bde82cd98ed02e480c1b6d104e1a6d3ce990fd8cef1c7fd01a2f8d6e8ef0c9aa0f4e2d30e97c786fa9b059dc4fb97ff0ad9998a94f101df96feb2d5079aeb8dafc72732b008e70302008901040081029b000603ee010280dcd0b6e70786cae6e8e31192a793ccdb01d88ed28ed706b5aeea98c30bbb9d80cabf0186f2d5beb7068ce0ebf0b312efdba381b103b5c2e1c3ad0dc19f8ea7a512c78da4d9a102e4a6e4f38d07ea94fba58911f5f1a8898102bbd8e6cafd0bcdcb98b6c510d3b9aee8c1069f8f83dcb90ba4fd9a8eb510829db298a14884f0da9d0ad3e19dbe950fd9cfb3f09107fcc393918f0d82b1a9c38b02ce86feb78307d3f594e8ff0cb195acf2eb11b783c3a4e70782d99898df0c88c7aecadb04abbb8debd909b1a9a49dd513bd85d181cd0482ed8fc3c910e5e7c6d4c701abcf8596c30e8ec9bca7c1272dcf08d501ee000601f20169a9c1e88b14aac3c4ec970ff1f8e2c4af0dd5d3b1b0bb02c898bbccf72bf38ab98311d0e7dca99b0fb4c2ab95a70ea6afd2cbad0c8a8aa1b7b907d1bfbf8fd105b59a8dfbdd10859eccb0990de8f99b9ca509b0aeb8f4bd07948987e0c913c2fcbff9f111a6d78ee5fd0cee8cacbe950ad1e6fbaaa115a1ebb9dedd1385c688cae90eccfba6a3810cb0d5f58f8d0ba2c39cc59309869debb19f04cdd38989b702b1add7f5c30d81b296a9ff0ae58ce5968b06acc282eea304909cd1daaf038289f990b565e4c7fcc1128ad999ecd90feeb3e8d8e50ee0a1908eeb0cc3fbdefaf70bb5e986b0fd2728da08b503020089000003030000030307000104008101fe00250101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block42 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 1530 0x69b085e9a943b98dabc579939dd69d539ca598b91791cc89e572e2d4f2a126f4e3f6d97debb8f575e4db979d4fede2d9b903fff1ddf15fd0fac6ad23c6a1b7d97f97aaa09533a9b9a4cd0db2c0e6e93b9b859b8715a48cdda34afe9d87fb2587a4ca976ac4cce1e344cdd4a3ff7aa7e4ced754b0ec90f347cfdac8fb21d8e28b9757b2f2b5ef31bbf9f88b76f9a28fd75182a9d1f30594b8d6ab60e5c1bee760b985a4e33ac28ce6ff709c9d91d74aa5a4d3f30e9acbc59f69ebd4addb1dfde3b29379ceec9acf6ceddad2d746f6e294f37cd0f2bfcb56d9fa81e71acfa0f39376a0a9dbcf2ab2b8e08704bbc0a2a332a484d6c10cad8c98dd42879cc3b51c90a485d161cdcc9d9d3bd6d3dfb971b0e48a914bb9ebccad3ed8da84b518e1e1c6d14ebbf1f1a928c4f9b3c56e82a1cb91488ba98dad7de5b9b88557eec0faa1048f84889f5fe08cf0db13f29bf5936fc3a4ddcf33b8cbcefb0dc1d39197439be3bbef1da4eafe8b4b8dafb2a92596b6f4c55af0c79f9d34f9cee1b962e29395d73ceb9ad7f36ad3df8c914f498709e1038f000602f40102d101df00820181b0b889010aec882ac71100082901050e01d200820300082301028c01d60082018297f4870109c49429a711000c2301070100061d01e701d1008201c4ecdfaf0108c4fa28b103030089140006029901030301d601cb008261c5dc850108818027a803030089000000000ac1fcc99bef0cb1b4e5fe8b1090a59fc2c311ffddbca4df0898dbeeedeb0a88948bd0870de784c594bf0fd6bce1f6db07848bc1d6e908f3c3deb9850cd2b497fdbd0ec1ecb4dfd904daeae7a8e506caa3848b810aa993bdcfb90c98cbdab1d508a9b2ccdd01f7e1cfaef905d6d288f3b107c68aa5d5cd10f3a3b5c0d912e2dbd2a2f503adb1aec5ad059ce9cba7c90fded388a9d711ce8ba58bf30298e181aeab0488999e90c70db5b2adfbd30fa4eacaddef1383db84a2a701def8c3e2c30ca0e280e4d10e909a9dc6ed11ef8ad78ba54aa896cbc10b8c91d3cdcf0cfbc9f0afeb04a998d08ff92734a608fc03020089030301cf01c9008200000295000603f00111c2b5f5a8d9088dfcb1fcdd09858fe3ece513b0dcd988e90beac9f9bcfd02b690b6918103ada3e881890dd8f0dd9d8d12eed797eb8f09ba9dd4bf930ab1b186af9b7cf7c3839f0d96eb9bffb303e2b1d8d3b704d9c58ac3bf0f8591ffdfc301e793a4a7fb0c92e099c3ff0d89f3cbb48703d5ba88888b0fefade1849f06baf49dd8a307b287cfc8ab11ddd4c4e4af0393b4c6eab10dbf81bc86b50eb694edf6bd0581dbaacac1119bcf83c6d507e795c09ad908dea8f28ae11389f5e7a6e504bfd5e9ace70eeba2dec8eb0fe2b690b8f306adfccd8cf70bc3e387daf9028fa9c4aefd07a58ffefcff272fae08ea01ee000703ef0184bbe9bdb50e9ca282dfa913d490c68f910bf498f09d850f83fea18ac907a486cb98bd0cdbf58ec8a504fbfdb8d6990bc7f0c5a79303e7f8efb587099fe7b2e4ef01bfefdcf2e304cfd58de0a711e7bba7829b02a7cbfb9e830fbfb294bff70bd6fc8de6cf03f784b7f4c309aef2fba4ab01cefba5b29f04dee0d69fe311f6c6efc1d702b6d7c3ddbf0fcebddcffb301a2d2fabcad0ebab993dea113f2a7d78e890c92b0819bfd0fa295b289c107c29ddc97b50cfa8c9fc79d059a94c9d5910be687d6a68b04869080b3ff09bdfec3e3e701de86edf1db08a9f9fac2d54a82a4d0c90795f5b1a1c3272aa108ca01ed000601fb0103030000030307000cd5f19ab9831699d1c1caef12c5f18ee8c705aeb0b4f4b307cacff6c1cf118eb09dd3bb0dbacfeaf193238f90fcff0584ffa4c5f50ec8dfcbd7e10af4ff98f5b914b8dfc087a516d4ff81d4c109bdbea7e0ad05e9ddf4fe850fadbe9c8ff10cbebcb9e5d916829ce0f7c512aebcae959d0596fbd4a18907b39b95eea510f6fbbd80910da39b8a9de90bdab0a9d504edcac3f2cb0eb1aaeb84b70addcab8a28f14a1aadfb3fb16bdcaa1819709a689c78d8305d2a994aadb0f9689bbbcc713f7f9cf85bd06e0b8f591a9038cd8c2af810cd0b8e9c0ed11b2a8fd89e3049ae8a395cf08fcd8b6dec52725a2089e0302008900000104008101ff002b0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block43 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨149,1,false⟩],163,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 333 0x18e2ecbc8d09a4dcc1c113a8c9fc8903eaba81bd08b484fc8121f682b19502f9e2bbfd1cbbdff1911cd19bfb19deced18f23e2bc8bd714a4ac918b18edf78bcf09afe7918313b3d4cbcb03f5c4d0ff2190b5bb9711d2a5c0cb1bd692fb930c988380c710e1cdfb8b01a3be80bf0ba7abbb8724e9a8f09b08ca9a9b85228c97d099038ff7db811cd1f59095219bc08ad911ddb0908d1be19dcad50ca38dd08919848caad309c5fcb08713c9e9eacf048bd9f08310ecd8cacd01aec8d0810e8fc7aacb274cfd0a8203020089030302fc01e8008273dac0b1010bb6cc2bd70303008901e1000a14010701010306000300081d01070100062d01bae6c0c70108ffd129ba0a000c160145e5c78d0108b88428ad0a000a1c01030301de01d100826fc28ff301089792289203030089000018000510010804010908010303000003030700010400810c002d0101000100
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block44 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨139,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 489 0xa1c0166ebf6c1010ae2952bf303030c000b03bb010501db01029d01e4008201a2a4ed8f01a2eed2ab01a4829ce301a4cc81ff01a7bcfc8b01a886e1a701a99aabdf01a9e490fb01aa8983c901aad2e8e501abe6b39d01acb098b901afa192c501afeaf7e101b0fec29901b1c8a7b501b9d1b0bd01ba9b95d901bbaee09101bbf8c5ad01bee9bfb901bfb3a4d501c0c6ef8d01c190d4a901c1b5c6f701c1ffac9301c392f6cb01c3dcdbe701c6cdd5f301c797bb8f01c8ab85c701c8f4eae301c999ddb101c9e3c2cd01caf78d8501cbc0f2a101cbe5e4ef01ccafca8b01ccd4bcd92709d2bf2af501cf000c01da0172ccaed3010985de29e303030c000a01c40101f901dc008201c0c2e1db0187e19ca7169e91bf01aaa3c28b5ba2dd8722c197d37de582eb4583bdb728d2dadd01bcd88ba94b9580c112b3bb8d019099cc8957b886d501b2dbf1ed79faacb90192c0b8e159def3ad01b582dec57ca199912da0b48d01c1a5e4d94fe2d9f1178194bd01c7b7a7e3018ed5e2af1d92d7c701b19888936297a38f29b5dddb0184d9c8f34bf883bf2fc7a0e501c3ccd1b15289c6c919a8819501c9de94bb0190fccf8774cbecad2708e2bc29c80302008900000000030301c2000614010104008104000504010d08010303070003030000010300810c002f0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block45 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],141,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block42 (.cons rankNinePacked7V6component_52Block41 (.cons rankNinePacked7V6component_52Block40 (.cons rankNinePacked7V6component_52Block43 (.nil)))))
      24 562 0x6049001068ddadd9311e7afacbf01dacbda870db4a0a9b320b4bac4ff04ce82a39b1c81abc1f31af3a08f0687ddc7e511e1b2979101d4cec4d90daea3948520aebdafd104c8858ded1bfbaeacc514f68ae105fbe39d8911d5b7ecb501c8d499fd0da2a8e9a920a2c384f504bc8ae3911befb481e908fbe08505f5e687db11cfbad78701c2d784cf0d9cabd3fb209cc5efc704b68dcde31be9b6ecbb02fecad705efe8f2ad11c9bdc1d901bcd9efa10d96aebecd138398e6a31edcedb5cf24c9d7dda52751f00a9b01c4000602be0103bd01ee0082019cd3e48f010c93e02cc10303008915000b010105029f010600029ef69da4f8b90d9494c3fdbd01a7889b8093c501f4829e9e9ec9029688a2b5cfdd04a699d4d4e1019e9aa090eae901eb94a3aef5ed0291d1a4fdfbaf02decba89c86b30199e3a2d996bb01e6dda5f7a1bf0288e3aa8ed2d302d5ddadacddd70190f5a7e9eddf01ddefab87f8e301f787b4b0819b02c481b7ce8c9f7f99b28b9ca701cc93b5a9a7ab01ee99b9c0d8bf02bb93bcdee3c376abb79bf3cb01c3a5bab9fecf01e9e2bc89849102b6dcbfa78f9571f4b9e49f9d01beeebd82aaa101e0f4c199dbb502adeec4b7e6b96986bef4f6c101b680c29381c501dcbdc3e2878702a9b7c780928b64cfc1bda29301b1c9c4dbad9701d886c6aab2d902a580c9c8bddd02cbbdcb97c39f2706ef038c02ac03020089030306000303029d00061401030300000400050401070801070100050401030300000103008108002b0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block46 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨137,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 113 0x30303037ee2acb3010af6a42c9c0e001246010ee6e3fb0109e4c12b9d0a00082a010701010306000300081c01028001de00823382fcb70108f2ee29ee030300891400061401061a01030301e301da008200000a000504010f0801070100050401030300000104008108002b0101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block47 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨131,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 116 0xa50015f9baff1010a9df02c9a0a00071701063a0182fce9db0109ccb82b840a000c1d01029801e7008201b2b79ba50109a7832ae811000a2301062901030301f601e3008201c3d8dcf30108b6bc2a94030300890000001a000c1401080c01070401000003030700010400810a002d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_52Block48 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block45 (.cons rankNinePacked7V6component_52Block44 (.cons rankNinePacked7V6component_52Block46 (.nil))))
      14 869 0x30303037bf1d4c50110aada31aa0303008912000905ad0188c2d2dd44dbcdf10189f4ba99468db5ad018cd8899148f184a5018e89f0cd4aa2ebe1018ee2e4ab4afbdfbf019094cbe74cadc6fb0192f89adf4f9195f30194aa829b50c2fdaf019ba387c757bc82db019cd4ef8358edea97019fb8bdfb5bd1b98f01a0eaa5b75d83a0cb01a1c399955ddc94a901a2f580d15f8dfbe501a5d8cfc961f1cadd01a78ab78563a3b29901a7e3aae363fca5f701a995929f65ae8db301a9ee85fd6687819101aac6f9db270f84c72fd3030201b7000c03cf0104a7fdbfb71eaface2b309e6eebecb23ee9de1c714e4d0bcf30ac0b1aaff1aa3c1bc870fffa2aa931d82f9fbd112dedae9dd22c1eafae5189dcbe8f10993fec49d239bade7990ed2efc3b104aed0b1bd05e1d68aa51fe985ada10ba0c789b97ca7f7c5169ea987e10bfa89f5ed1bdd9a86f511b8faf5811ebcd2c6bf1498b3b4cb23fbc3c5d319d7a4b3df0acdd78f8b29b7fd97108cc88e9f05e8a8fcab12ec80cde908c7e1bbf518aaf1ccfd0e86d2bb891b8aaa8cc710e68afad31de9e2cc912759860ad301c6000702f701da028000827c84a6a3010d9c832eb50f000801e5011e88c1eca910dfa29a8d1be983d9f50ebfe487d917aa87b58d0a80e7e2f1158ac9a2d907e1a9d0bd13faea99bf06d1cac7a311dbac878b04b28cb4ef0d9cafe2a325cfb0f4a70afcf1cfef23aff2e1f325bbdbd88b1892bc85ef239c9dc5d715f2fdf3bb1edda1a0ef11b481ced31cbde38ebb0f94c3bc9f1bae8485a10e84e4b385198ec5f2ed0be5a6a0d114cfc9ce8507a6a9fbe912b08bbbd10586ebe9b511a0acb2b703f78ce09b0f80eea08301d7cecde70df18f96e947efc4cd0ce1b08dcf2753dc0ab901c7000701e401ea01f900824e80ca9d010cb6da2dc70f000d330113010108170101b3f1cdf9010ee8ef2fa60b000801b101030303030700028ceea3910986cfe4e10b97c782ef02aaf0979f0ce1c2b9d70dc6c0958b0685e2ec9509c2d3ccfd0281f6a48755fce1ad05bee784ef0b57e20ac9410006520104b601fd008203030303060b00055b0109dda5a2af0d82f7dbdf09e0d4a0b10d86a6d9e109e592f38909e7b29cb509e8c1f18b03a1dbd18303a2eba5d906c7ae8ab30d8fa3ff910b52c20ab003020089030303d201f60082288680af010c9fe82d9d030300895600170101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block49 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨127,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 1593 0x7c3ad92ed01ccd6a0bd08f2a6ceb302fbcfdc830adbc8c8bb0bd099c5bf0c8ac28481098f96cae909c9bf89ab0398bfd8b906ce93d0930b478e0aa63c000703cc01e101f80082208c92ad010ac7912cf30f000c03cd0102bb01ef008201c1cae5e946eda8ad1e99a3b570a2dbf971848acd01c38dc391019ab9be991fdc80dd48e0dcff019aea95c3729690cb01c49fc98f01c580f7e34aa3baa721cfb5af73d8edf323f3c1ab75fcf9ef4da8f4f7019fb2adbb01a093dc8f25b69ed301c9c98fdb4eebd29f77f0aec101c9f9e78501a1a5e28d26c8a4d127a9d3a579b38be950df86f101a2e8bfb501cbed9bd7518fde9b28bbd9a37ac591e701a3c9ee8928ecb0cd51f18cef2709f3902bda030201b80006028b0107fad59db5ed0db6d7acf7c108ec8eecfae90ea890fcbcbd0acf828c84e148b7bcc6b50bc0bbdbc9dd01b9f18c8bb10497f293ec9b09d3f4a3adef0589abe3b1970ac5adf2f2eb06ec9f82bb8f0ca8a191fce307ddd8d2808b0d99dae1c1df0c94f8dfd8f7028eae909acb0d86b2af9df302ffe7dfdfc70ee9a5cea7eb04e2dafee9bf1892beece705d494ceaebb08b295d68fa50dee97e5d0f909a3cfa5d4a10edfd1b595f50b86c2c4de997ff7f59fed0bf7fc94a39501f1b1c4e4e904cfb2ccc5d30a8bb4dc87a705c0ec9c8acf0afceeabcca30ddaefb3ad8d03d4a4e3eee106b2a5ebcfcb2740d409fc01ec0007029301ac01ed008201b1ccf2910109ccc42bbd03030089140006049001030307000d8bc4f2f5eb09e293d2a0f7038fb190f78f0fe6858ca29b0f979484f9d70bede2e4a4e3059b80a2fafb01f1cf82a6871cf6b1fbcd0cf3caada6d906a0e7ebfcf102f7b6cba7fd02a8c5c3ffb90eff99bfaac508acb6fe80dd058385ddabe906bfe3e887910396b2c7b29d0cc3d5a288b5099aa481b3c108cbb2fa8afd05a281d9b6890ecfa4b48ca10ba5f393b7ad09d19ac38cf306a7e9a2b7ff0fd58bfd8e970cabdadcb9a30bdce9d590df08b3b8b4bbeb01e0d5f392830eb7a9eebd8f0ce2d19e92d509b99ffdbde102e6bdbc93f90fbd91b7bf850de8b8e794cb0abf87c6bfd708eaaef6959d273ac609e901f20006028c01028501e9008201ab9bdfa70108d8b82ae9030300890000000005dbaa9298ff1085b3cc91db02e3da9483930d8de3cdfbef0defb0add7bb079ec3d1d0970af7e0afc1cf04a6f3d3baab7ebda5b6d90ba8c6dfafb50f81e3bda0ed08b0f6e199c90992c3c0f59502c1d6e4edf1069af3c2dfa910c4fcfcd88508bfd9e1f28d01eeed85eae905c889e3dca10ff2939dd4fd10d3dffdb0c90a82f3a1a9a50ddc8fff9add078ba3a393b903e2ecf58fe70e8cf6af88c36b9cf6f9fb0b95a6b0f2d70bf6f390cea305a686b4c6ff08ffa392b8b702aeb6b6b1931080f69eadc109b089c2a69d0d89a6a097d506b8b9c490b1039083968cdf0dba8cd085bb0a91d6a281e927349f09c503020089030301e501e200820000000003030298000601f70106e0e190a903d5ddb59eed0af3d6ddbbf50ec2d3b1cab90e9aa389938d11e99fdda1d106d3f9b8bed90aa2f68ccd9d0c8ab4b6d4bf0fd9b18ae38304c48ae6808b089387ba8ecf07ead791d7a30bb9d3e5e5e724adc182ef03f3aa9591b311debc94dceb02fa999bebaf0a9892c488b70de78f9896fb0dbedeefdfcf118ddbc3ee9305f8b59f8b9b09c7b1f399df0baef09da1810efdecf1afc503e8c6cccccd07b7c3a0db91078f92f8a3e50ade8fccb2a911fc88f4cfb10397e5fbddf504ffa4a5e59708cea0f9f3db0fec9aa290e30187f7a99fa702efb5d3a6c906beb2a7b58d08a5f0d1bcaf272e89099401ed000e01fd010db7b0d98efd0ce5a1e189910bc183f0fdb90aeef4f8f7cd07d4aaa0dab107829ba8d4c505ddfdb8c8ed058beec0c3810eb9efa8808b0de7e0affa9f0cc3c2bfeec70bf1b3c7e8db08d6e8efcbbf0884d9f7c5d306e0bc87b9fb068ead8fb48f10beecc5e2a70fecddcddcbb0ec8bfddd0e30df6b0e5caf70adbe68daddb0a89d795a7ef08e5b9a59c970893aaad96ab11c1ab94d3b510ef9c9ccdc90fcafeacc1f10ef8efb4bc850bdea4dc9ee90b8c95e498fd09e7f7f48da50995e8fc87b912c3e9e3c4c311f1daebbed710cdbcfbb2ff0ffbae83ad9305fb9ea3ea9d05a98fabe4b10ed79093a1bb2728d208f60302008900000303070003030000010400810281002d0101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block50 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block49 (.nil))
      20 2098 0x10bb828e8f028e87efab01c8da81e30fb0a6b2ff1c8d97898b0de09ceaa70d9aeefcdf1b82bbadfb13ebfe9ec905bf83ffe504f9d6929d12e1a2c3b903a9ccc9c5119198fae110cbeb8d99029ef0eeb51acdf6bfbd0ca0fca0d90bdbceb39119c39ae4ad0a8bc4eab917f3919bd517ade3ae8d0980e98fa901eaabfff70fd1f8b1930f8ccac3cb5fd0a4e70dbcc0faf31ba48dac8f1adedfbec70cb1e59fe3059ba890b11382f4c1cd12bdc6d4850490ccb5a1198ed5f5ef0ae1dbd78b03cb9ec7d92777c40c8d01c7000601e9012a8a02cf008201a4dcf49b0111df8f34e311000a01e8010888effc8515b7b1ecb912dc8385a102d292add50ac9f6cfd917f8b8c08d159d89d8f505939981a91ac6d39dc30abce2c5f707e1b3dedf158ff5cf931d87d9f1970cfde999cb0aa2bab2b317d0fca2e704d1b4d0bf11fff6c0f30fa4c7d9db1cd389ca8f0792bba49314c0fd94c711e5ceadaf01dbddd5e3178f97f1fd0785a79ab104a9f8b39911d8baa3cd19d09ec5d109c6adee8506eaff86ed1499c0f7a10c94c8cbbb19c38abbef16e7dbd4d706ddeafd8b1c91a599a50c87b4c1d90482bc95f32778b70beb01c800065c012cc002bd00826c96f8890111f0a033ce10000a5d010482998ed303e88f99830bd1a9908d0bb79f9abd04dcf4d28501a2dab3810cac84d3bf05ebe480d7048ed6f19505d1da8b870ab4edcead0b76d90be03c000601e7012dc502b800820190f79b930111cfaa339e03031300080a98011fa1918bb917d6bc8abd08c19288c576bd87c91b81a8f2dd13b6d3f1e104a1a9efe91cd6dfa6ed18f1b4e6af11a6dfe5b30291b5e3bb1ac6eb9abf14d1cccdd30d86f7ccd71df1d882df16a78381e30c91fc9c9b04c7a79b9f15b287d1a70de7b2d0ab07f29483bf27bf82c311929fb8cb09c7cab7cf05e29ff7911e97d5ae950f82abac9d07b7d6aba101c2b7deb519f7ed95b90ae2c393c10397ee92c51fb2ce8a8717e7f9898b08d2cf87930187fa86971da2d9fdd915d884fcdd11f2dabc9f276da20bad01c6000603b4011dc702a2008268fbc0cd01109c8c31be10000e0aa4014aa7bfd6853aeca0c6d11bf5e2a7e90cbac398b524a1f6d3b114e6d7c3fd5affe8ad954bc4c99de13da6b3d6892deb94c6d50ef4d6a7ed64c986a0b917a0ead3b507e5cbc4814dfedcad993ec3bd9de5049e86928b59f2b68ad73afbf7ebef2bc0d8dcbb43a88c97b733eced888314f6aee99b05bb8fd9e75cacc99a8f4cf1aa8adb2dfaebebf31ebfccdcbf36a78097bb26ebe1888707f5a2e99f5dc9d2e1eb42aab19a9732ef928ae313f8d3ebfb04bdb4dcc71ca4e897c30ce9c9888f5382d9f1a743c7bae1f335a9a59a9b25ee868ae706f7c7ebff5ccbf7e4cb0fa3dc97c764f88c90934681cdf1ab36c6aee1f761b0c6de9d51f5a7cee932fee9b08123c3caa0cd3baafddbc92befdecc950cf9a0adad62cdd0a5f954afbadea144f49bceed25fdddb08516c2bea0d12ea9f1dbcd1eeed2cc996587e3b5b155ccc4a5fd1ba78d9aa30bebee8aef5284fef48742c9dfe4d35ab1939fcf4af5f4909b2bffb5f1b31cc496e1ff47aeaedea537f38fcef118fcd1b08909c1b2a0d534abca9cfb24f0ab8dc74fdac389ed4f60880b870390000603af0107960295008201bb8293c5010ea1a0309b11000806ef0141bdaef3bb44afd994ef4a94add7d74d86d7f98b5bc2aba08f5eb4d5c1c36499aa84ab678bd4a5df26d19189b729c3bbaaeb2fa88fedd3329aba8f8740d68db68b43c8b7d7bf49ad8c9aa74c9fb6bbdb199b8294b51c8dacb5e921f280f8d124e4ab9a85339ffec1893692a8e2bd3bf6fda5a53ee9a7c6d967a9f79ab101a18ecbe50785e38ecd09f88db08118b3e0d7851ba68af8b9218adfbba123fd89dcd531d1bbc6a934c3e5e7dd3aa8baaac53d9ae4cbf94bd6b7f2fd4ec8e294b154adb6d799579fe0f8cd16e59ddca519d7c7fdd91fbc9cc0c122aec6e1f530ea9a88f933dcc4aaad39c198ed953cb3c38ec909af8ee7a30ca1b988d712868dcbbf14f8b7ecf323b48b93f726a6b5b5ab2c8b89f8932efdb499c757be83ed9f5ab0ae8ed3609582d1bb6387acf2ef08c7eda9f30bba97cba7119eec8e8f149196afc34a87f4f89d4cfa9f99d152def3dcb955d19dfded648cf1a4f166ff9bc6a503e8dd998d06db87bac13cd1e6839b3fc490a4cf45a8e4e7b7489b8f88eb1596dae1c518898582f94dffe3cbd34f5aa80aed0390000603c00105a8028c008203034df7e1dcbd47a9cafcd13a8d9dbcf933bf86dd8d12b894fdf10be9fe9e8501cbb4c6dead01c4e6affec101c1bfa4cecb01baf18deedf01add4e0af8701a786c9cf9b0185ffd7efff7fb1c19093729593d0bb6bc6fcf0cf0f80beb2e708b2a7d2fb01c7fcf093a301c1aed9b3b701a0a7e7d49b0199d9d0f4af018cbda3b4d70185ef8cd4eb0182c881a4f57bf9eac5896eddbd85b1688fa6a5c54788b4c6a940ba9de6bd339df0a6e52ccfd9c6f929a8ce978322dab7b79715be89f7bf0eeff397d30bc8e7e7dd04fad187f101d3c5d7fb270db3fa2fa803020089000001e5000701f001c001f90082030307002b9eb08123b8b393a51fb3e8a9ed1db1c2f59113a687edc511a3e2b8e90d9f97cfb10b9cf29ad50a9bdfc0a70899ba8bcb0494efa2930292c9edb71d96c8fdeb1b94a3c98f178fd8dfd7158db3aafb1dfce1e0f31bfabcac9717f5f1c2df15f3cc8e830be89186b709e5ebd1db05e1a0e8a303defbb3c702dde8d9995bc3a4bd21e6b2d3851fe48d9ea915d8d296dd13d6ace2810fd1e1f8c90dcfbcc3ed0ccea9e9bf0acc84b4e306c7b9cbab04c59496cf03c481bca101c1dc87c540c9ad97274fb10ac403020089030303c20280008201caef8cb5010be4b12df60303008900000000030303030701f200240101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block51 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨109,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 1050 0x497ce89d4e50ab9ec88989908b4d6beab810da2f5fab502a595e0e3b908c7b3dfa6ed06c29e95b9d50ce4bc93fd8901abf9ccaae307ce97caee9705c9828180ff0beb9fffc4b30e8392eaadb705dbdfa1fceb03d6c9d88fd309f8e7d6d3870a9ea298cadf01f6eed09a930ebbaacda0fb0693f784f0af08abe9efd9b304b6a7a8e70cc8f2a4afcf04a1bedbff8307b2cddba0dd0dd4ebd9e4910bcfd68ff6f903a8a2c7c6ad05c095b2afb10be2b3b0f2e509dd9de785cd01b5ea9ed58104c6f99df6db0ae9979cba8f08e481d2ccf73cce8a9cab03cddd89be8509effb8881b90d818a87a393273cf00aa601ec000703d901c60288008231c0baff77d2d7db37909b937da2b7ef42afdbbb0188c1f89747ffbbcf018e91d8ab01b19ae6d92ac68db501b6eac6ed3095edc901c28a87953bb5adf101c7d9e7a941858e851781d28d5d93eee91cd1b2a162e3cefd27f0f2c96e838fa52dc0d2dd73d2efb90196dbfde71087a4c3019cabddfb15d784d701a7cb9ea320f6c4ff01ad9afeb726c6a59349cfb3c1018fe1d09d4f9f93d50195b1b0b101b8babedf31e5e5bb54eef3e9270984d22cf1030201b600051d010502b80102a6028000820192b6aed50108b38f2bd511000a02970101fd01f00082030307000f8dd4ffead301fdf48aa0ff07aebcc7b9d70a86e0e6868307d890eaeddf0ab0b589ba8b0fe0fdc6d2e302d19cd1898f03fdaee0afa506d5d2fefbd10c869bbc94a90edebfdae0d50cafefdfc8b10f8893fe94dd04d0d7a797b507a8fbc5e3e10dacecc9e4c91d8bd49af505cdd491b3cd08a5f8affff905f7a8b4e7d508cfccd3b4810e809590ccd970b49b8385029cc6aaa99b04f4eac8f5c70aa5b3868e9f0cfdd7a4dacb0acf87a9c2a70da7abc88ed302efeef191ab05c8938fddd706f4a59f83ed09ccc9bdd0990efd91fae8f101edb1859f9d0399c394c5b305f1e7b391df079df9c2b7f52735d709f1030200890303029301fc00825884a4af0107fbff2b8b03030089000002930008028601030301fc01f60082000000000dd3989eb8af06d99a859acb09b6efefe18302bcf1d6c39f7e9f92b2ab0ad5f39696c70db3c980dcff06b9cae7bf9b02fccbdaf0a90cd49fded4c50fb1f5c99afd08b7f7affd9906f9a4ebeca510d0f8efd0c102dcfcbd94f90cb4d0c0f9950ef2d78de49d07f8d8f4c6b90ad6aedf8cf103dcb0c5ef8d029dde81de990bf5b285c2b50ed387f088ed07d989d6eb89049c8aca9c970df3dece80b310d1b4b8c6eb09d7b69fa9870898e3db9893019ee5c1faaf03fcbbacc0e70dd48fb0a5830a9790a3d691039d928ab8ad05fae7f4fee50fd2bbf8e3810c95bcec948f059bbed2f6ab01debfc6a7b9272fad09d1030200890001ff00081001080c0105080103030000030307000189aeaecd3aefa6a113cfe28b030590ac26e103030089010400812300330101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block52 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨109,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block51 (.nil))
      23 2342 0x7bb8abbd318b5e2aa8f03ab808ee714a5d7fda316caf4b19f0c85c3a3cb12baea84b307f5b8f6df02d2e0aff513cdb89eb11a82deff990fbdadf1c511e2caa5c1079d9997ed0dd2bff8d5038d8eeb8114c29594c909fce486f510b28ae7dd05ecd9da890891f68e85198ccdfcc10481ebe19914fcc3cfd50fd9eb88eb0594b9fb970bc9e0dbff0184afceab03a9cc82a714a4a3f0e31ad9cad1cb109499c3f70af1c0fd8d2c8fefb906e1b6d0a117dc8ebedd12b9b5f7f307f484ea9f02d1aca3b527738e0ca001c7000603b3012bb502e6008249b98e9f01118b9735b510000603b4010a08d1014486f892a74f8b95d6eb0ea09ae78319a4b8abc750b9cc829b04cab3cdef1ad2eed6f725d78c9bbb12abbde9931dafdbadd733b896b6df3ebcb3fba31ede91d98729e2af9dcb3feaeaa6d34aef87eb9750b196cdb904c1fe998d1acab9a29525ced6e6d905f0b4c4bd10f4d2898126fd8d92893281aad6cd1ed5dca4a529d9f9e8e93fe2b4f1f14ae6d2b6b52b88b09499368ccdd8dd4c9588e1e525f0adb912929dcaed1d96bb8fb1339ef698b93ea393dcfd1ec4f1bae129c98effa53fd1ca88ad4ad5e7ccf137aa999ac942aeb6df8d01c3bbefa50cc7d9b3e943dced8abd4ee18acf810df68fdf9918faada3dd1ebcbc85ff29c0d9cac33fc994d3cb4acdb2988f2aef8ff5f335f3adbab74bfbe8c3bf0cd08f9343d4b7d5db4ed8d59a9f0deddaaab718f1f7eefb50878bc5cf0497f391a31aa0ae9aab25a4cbdeef2ae6dac19135eaf885d54bf3b38edd049adab13799aeb185429dcbf5c901b2d185e10cb6eecaa511f8fdacc71cfd9af18b3385d5fa933e89f3bed743cc82a0f94ed09fe5bd5492aec7df4f6ff70bf8038d000703ae01d102d1008201bddbd7c70110ced6348510000803ae01439ffcccd944bc86f3b546f49bc0ed4890a5e7c94e9cd9a9954fb8e3cff151f0f89da9538d82c48509fca8c5ed0b98b2ecc90dd0c7ba810eecd1e0dd14f985a2a916958fc98518cda496bd19e9aebd9947c4a8ded748e0b385b34b98c7d2eb4cb4d1f9c752c185bb9353dd8fe1ef5695a4afa757b1aed6830ea0d4d7eb0fbcdefec711f4f3cbff1390fdf2db199db1b4a71ab9bbdb831cf1d0a8bb1e8ddacf97508d8182d351a98ba9af53e19ff6e754fdaa9dc36ff3c2ef028bfde9cb04c492b78305e09cdddf16e9acfbe71885b7a2c31abdcbeffb1bd9d696d721e689d8a3238293feff25baa8ccb726d6b2f39354b1ad94d155cdb7bbad5885cc88e559a1d6afc105949fd4ed06b0a9fbc908e8bec9810a84c8efdd1b8dd98de51ca9e3b4c11ee1f881f91ffe82a8d5268ab5eaa127a6c090fd29ded4deb52afadf859158d5d9a6cf59f1e3cdab02908dfec303ac98a59f09b8cbe6eb0ad4d68dc70d8ceadaff0ea8f581db3c83efa3993d9ff9c9f53fd88e97ad40f498be8914b5a8c3a715d1b2ea8343acad8bc14f699d0bdb038f000601f2012ac402c400820189c080f9010fcfaa338911000a01f10108a902a90082030307000f92b6cfdb14c7f499e71fb2efadff04f588f7bb0d98e9a705c2d6b3b310add1c7cb15e38f91d718bdedf6dd1df3abc0e908eb82d4b10ea0c09ebd09b8d090a90eee8ddab519d988eecd1f8ec6b8d90ba1b8c49110d6f68e9d1bc1f1a2b501848aebf11c8fbedead01d1d8a7e90cbcd3bc8111f291868d14ccefeb931a82adb59f04fa84c8e70aafc292f305c7d284df0afd8fceeb15e88ae3831b9dc8ad8f1df8a7929503bac0dbd10ea5bbefe913daf9b9f516b5d89efb1beb95e9871ec5f4ce8d275cbf0baf01d100065e0108b202b300827bd18197010dddbc31c910000e05f101059680d3bf10c085df089da8b2c10397e7e4e102e2e2e7b905c081f505ea8ac6bb0abac696f301f8d8ece905b585c99306c994bda10b52ed0b8f3a000601e501058b02a700827be9ddbf010ca6a130bb10000801e5010bac83b3811ca0b9eea51aefcec0ed08caacd89116dd8cb8c504b7eacfe90386ffa2b113fbb5ddd50ae8e4e9a71bdd9ba4cb1aacaff79308878e8eb71699edeeeb03f4cc868f02c3e0d8d713b89793fb09e2a7d5f31ad6de919719a5f2e3df0780d0fb831593b0dbb702ee8ef2db01bda3c5a312b1da80c7099f898c991a93bfc7bd18e2d49a8506bdb2b1a914d09291dd02aaf0a9817a84fbc911eebbb6ed08dbeac2bf19d0a0fde3189fb5d0ab05fa93e7cf20819b97a10ddbf9aec504c9a8ba97274dda0ae901c7000603ae010494029b00823dcaedb5010bc4b02f9710000803ae013de79c89db65bfc899df4a96b0ecd70794edafcb62f4dab2cf1ff396f5c304c9ffc8bb2ca2abd8bf42b5e7b7a76a8e93c7ab4ee4fc9aa30be3b8dd9767c3a5e09b24c1e2a38f0998caf68730f0f7868b0fb095a7c53788c1b7c91bdfaa8ac143b7d69ac534bdd3d0b95c95ffe0bd40ece8b3b568c594c3b913fee0d5913bd78ce59520adf5b88d4886a1c891398c9efe8560e4cb8e8945bbb3e18102b9f0a3f51d9bf7b0a944f4a3c0ad29cb8c93a551a3b8a3a942a9b5d99d6a81e1e9a14ed8cabc990bd786ff8d21eac2ddf549c2eeedf92e99d7c0f155f283d0f546f88186e903f6bdc9dd53a795e9e510a5d2acd959bee09ba316bd9cde9765edf4fe9f22ecb1c19313f2aef7873bcadb878b20a1c3da8347f9efea875e8dabc8ef1b8be88be36abcc0abeb27bafceedf18c0faa4d34099a6b4d724f08f87cf4cc8bb97d32b87d9b98d52e085c99137b6ee9c895f8f9aac8d509597e2810d93d4a4f55cc4acc4fd19c2e987f162dbf6f6bb1fdab3b9af04b19c8ca72c89c89cab0ac8e6bde532a192cde910e0b0efa34f4bab0ae203900007028f01eb029900824090d3cb010b97b42ef70f0008028f010303030307000681b189fbc908dcf6a89f8d33fca6de95038fc1c581d902f9979eabad05d4dcbccef10b8be6f995f907a7d9b1bd01b58aa8c39f0490cfc6e6e309c7da83adeb0ca39fa1d1af0c8cf4fafb830188b5db96c706bfc097ddcf099b85b6819305fcc1a3dacb08d886c1fe8f2f8cc0bd97038ad1dee0db02f4a7b88aaf05cfecd6adf30b86f792f4fb02b7f390bf01b09ac2a2a1048bdfe0c5e509c2ea9d8ced0c9eafbbb0b10c888594da850183c5f4f5c906bad0b1bcd1099695cfe0950ac3f89ef1f70d9fbdbd95bb04f6c3bbd4c307d288d9f88708ffeba989e90bdbb0c7adad0d899396bf8f27449b0acd030200890303038b0293008234f7c79d010a90922e9c03030089028b002b0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block53 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],111,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block50 (.cons rankNinePacked7V6component_52Block48 (.cons rankNinePacked7V6component_52Block47 (.nil))))
      23 787 0x6e0f884fac905f6f0b4a5cd04a2e192fbd503b8d9c2a6d907ad87f4f4ad06c380a49fb104eef182f5b90484e9b2a0bd07d38fecf19f06e9889c9ca30594f8faf2ab04aaf1aa9daf18cb96f4c307b5988c968705e188eaec8f04f7819a979301b0eaf6e88b46e3a6938f06f9a8cadfd7068fa0fa8adb01fcfae6e1ef0192f3968cf307c5b8bad9bb06dbb0ea84bf02a382dedee101b8fb8e89e507ebc0b2d6ad0781b8e281b102ef92ced8c502858afe83c930fbdcd9d107cdc8d1fb9503959ac6d5b702ab92f680bb5783d4d6c307f3d0c9f88703bba2bed2a902d19aedfdad069fc1a8ce8f271bf605ac038601ed0006029a0106010005180146bdcffd0111aab132e80a0006180108160120d0f3cf01118abb32b90a000c160144f6ef91010fdcda30dd0a000e03cf0104c1a1c4a520ecabecf913ffe290e10dc9bda2d5109bb492f909e58fa4ed1fd9f4dfb519a3cff1a91688bdbaa30fd298cc9702e5ceefff1f90d998d321e2d088f71bacab9aeb0ebfe1bed30889bcd0c716b5c68fbf0fffa1a1b30392d7c59b1fbde1edef228fd8de931bd9b3f0870eecea93ef08b6c5a5e3059bb2eedd21c6bd97b114d9f3bb990ea3cecd8d10f5c5bdb10abfa0cfa520b48689ed19fde19be116e2cee4db10aca9f6cf03bfe09ab71feaeac38b1ccfd88c851699b39df912fea0e6f3275d910af101c8000601e30105f1028c0082030304c701fe0082030306110005028201089c98c69b16b5cd8aa70ede8bd3ff1cf7c0988b1be1f1efc705f0fbf59322a3e4fdab0cb2ef82f701bab485dd0fd3e8c9e907fca793c11695dbd7cd15808daf892399c1f3951bc280bced05d18ac2b9188195c3a102909fc8ed1ec388d18508d292d6d107bcc4ae8d15d5f8f2990dfeb7bbf11c97ebfffd119fb182e31fb8e5c6ef17e1a490c701f0ae96935adfedcf0ef494b1db079cd2fbb315b687bfbf0abdccc2a518d78186b110ffbfd0891f98f4949514a0b996fb22b9eddb8717c1b2dded2757c70ad803020089030304c90284008259b2bad7010cffc82ecb01dd00071c010506010700030303031efa9199010bb6a92d9c0303008914002b0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block54 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨103,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 593 0x30302a502810082030307000afe85c6ed910b98b1c0c8f50bcd89b480bd0be7b5addca10ceb918ea7950d85bd8882f90dba94fbbac10dd4c0f596a506a4ee86e09706bf9a80bbfb06f3f1f3f3c3078e9dedcfa70891f9ce9a9b08aca5c7f5ff08e0fdbbadc708fba9b589ab0bec90dd8ea30c86bcd6ea870cbb94caa1cf0cd5c0c3fdb30dd99ca4c8a70df3c89ea48b0ea8a091dbd30ec2cc8bb7b70792f99d81a907ada596dd8d07e1fd8a94d507fca983f0b9098084e4bbad099ab0de979109cf88d1ced909e9b4cbaabd02b9e1dcf4af02d48dd6d0930388e5ca87db03a391c3e3bf0aed90abf5b10b87bca5d19503d7e9b79b872738e70a9501fb000702a601c2028e008201a2e0d6850108b7b42ca9030300890000000018000510010502b10102a30288008203030303070b000502aa010288b695f6850f8d86b4ceb909dbabfecfa10782bee3cfd509a3da96a9d906caecfbaa8d019992c5aaf50e9de2e483a90cf1ac96c3c30a98befbc3f704e6e4c5c4df028df7aac59304af92dd9f9701d6a5c29fcb0c8288c5f8b309a99baaf8e703889da4aebf2fb089aef30adb938d87db0882a5f2888f0aa3c1a4e29307cad489e2c70298f9d3e3af0f9dc9f2bbe30df193a4fbfd0b98a689fcb105e6cbd3fd99038ddeb8fdcd05aef9ebd7d102d68cd0d8850d81efd4b0ed0aa982b9b1a108fccbebf1bb06a3ded0f1ef72849af2d70df6d4b9cb8b0cca9dec8ba509f1b0d18bd908c4fa83cbf327328e09f4030200890303029302860082000001fb00091801080c010b080107000303000003030303010300810e00330101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block55 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨103,1,false⟩],157,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block54 (.nil))
      23 2398 0x3698dfb0cd1bf1c3fbf939b7e5b1911f90c9fcbd3ff5f1b29925ced5fdc54394f7b2dd28eddbfe89019bbd96f13988fa80dd04bac397b53ca88081a10af8cf98bd42e68c82a90e97d5998146859282ed38f1c4a8c31ecaa8f3ef3c90caa98721e9aef4b342ced6aa8f28a7baf5bb45eddcaad32bc6c0f5ff03f4a28ee73be1def8d30793a88fab3f80e4f9970dd1b490b345bef0fa9f10f0ba90f748ddf6fae33ea38e98af23fbf2e3db41c29498f3279af8e49f4880a099fb2dd984e5a74b9fa69abf30f88ae5eb09a5ebfed34193a8e8bf0cc4f1ff9744b2aee9831382fe809f4af0baea8b16a28480e34e8fc0eacf40fbf390a526d4d7dbd1449af990e929f3dddc954ad98591f130b1e9dd9d4df88b92b533d0efdde10bfed0f6c943ec8de0b50f9dd6f78d478b93e0f915dbe2f8954dc99fe28118fae8f8d950e8a5e2c543d4d8889b29adbcd3c746f3de88df2cccc2d48b4db1ea89e7338aced59350d0f08aab36a9d4d5d7299686fbad0eeeebc6d92cb58cfbf1128df1c79d04faa3ecf33ce7e0d6df2fd492fcb54f6fcd0ca40390000603af0128ee02f200827d9adf8d0110c8bc35c410000a0fc70113b3c6aaf309dcbcb4c74bd2aff2ef41fba5fcc311c7f4ace707f0eab6bb49e6ddf4e3408fd3feb70df0d0b0cf0499c6baa3468fb9f8cb3cb8b0829f0c84feb2c302adf4bc9744a3e7fabf3accde849335e19988fd2c8a8f92d118dbfba5f90f84f1afcd33f5c78af12a9ebd94c516f0a9a7ed0d999fb1c1309ea38ed926c79998ad139985abd509c1fbb5a92eb2d190cd24dbc79aa111adb3adc907d6a9b79d2598b79a911bc1ada3e5089399b78d53e096ebe123ace59c8519d5dba5d906a7c7b98151f4c4edd51fd5c19fed15feb7a9c102d0a3bce94e9da0f1bd1de9efa1e11492e5abb564d1bedd4cb1cef3b147c689f89b3def8081ef2ac0ec959720e9e29eeb45dab7fa8f3c83ae83e328d59a978b1efe90a0df428393fdf738ac8a87cb24fdf69af31ba6eca4c74097c1ffeb36c0b889bf2392a49ce719bb9aa6bb14cfd5aba50af8cbb4f94ceebef3a14397b4fcf512e483ad99098cf9b6ed4b82ecf59541abe2fee93cc09e83d332e9948da71fbb80a0cf15e3f6aaa310f8b1af8d07a1a7b8e102b5e2bdcb4f6fad0c86038f000601f00129ff02e300827dd08eb30110c3e534c510000a01f1010bf702c3008203030700029eeccae919c2db85ad0be1a9b3b504f0d0cab951dbe18d17f5ca9bd10a9498c9d903a3bfe0dd0ef5b6fdff0884de958318b7f3e6cb11c79afdcf0da8a694a306b7cdaba716eae2fcef0ffa8a93f30a8e84c0eb039dabd7ef13d0c1a9b70cdfe8c0bb08c0f3d78f01d09aee931283b0bfdb0b92d7d6df16e4cef4810ff3f68b850292c4b98d19b6b2f3d11597be8aa50ea6e5a1a945b3cfb117e9a289f505a6d283d71ccac0be9b0ee98eeca307f8b683a713caada0c90cd9d4b7cd18abcbd4ef2761f10bd901d00006610113c002ce008201cab5acfd010ec3ed32ff11000e05f4010cfe93d2b50d94b3c5c50bcfc5f8eb0be5e5ebfb05a5efd2f308f2aac5d703f7a1f9a90ae3d7f8d105e8cfaca30af9f7ebe10cd585abcb0b57d70bb83c000601e70107e302c0008201b2e1acb5010d81fb31ed11000801e6010ea0c3e18b1cc095819717dbc191af04d79c81bb09adc5c1f717cd96e28312e8c2f29b21889492a706f486b2ad1593d7d2b910af83e2d11eced582dd028188939910a0d9b3a50bbc85c3bd19dbd6e3c919bf8284f106badcf4fd01d68985950ff5daa5a114cc83e5dd01c7ded5e91e878196810b82dc868d1292c4d69320b295f69f1bcdc286b708c99cf6c30d9fc6b6ff1bbf97d78b16dac3e7a303d69ed7af0ae687a7b51985d8c7c114a184d7d9019cdfc7e508acc897eb16cc99b7f71ddc8287fd27529d0b9101c8000703ad01e602b2008215b6dfc7010c9ab030c40f000803ad0126b0b2bcb914c0ae9cb555d198c5ed43e194a5e94fa1f1ef953db1edcf9119d1e58f8907e1e0ef853c93fdeb8d2aa3f9cb8906c3f18b8159c4dfd4bd14cab4a95395b8fde52fb5b0bddd1dc5ac9dd914cdaa8dd702dda5edd343ee90978b31fe8bf7873dbee9c0b32bcee5a0af07eedce0a75aefcba9e32ab0f5bcab18c0f19ca759d1dbc5df47e1d7a5db53a2b4ef8741b2b0cf831dd2a88efb0be2a3eef755f88c99d3448887f9cf20a7ffb9c70eb7fb99c319f8d8e2ef0888d4c2eb4999beeca337a9bacc9f06eae4dee759ebd3a8a3368bcae89b249bc6c8972fdca491c31dec9ff1bf5efd8a9af74d8d85faf3449583eaf132a4ffcaed0ec4f78ae561c5e5d4a10895d0b48d5b96befdc937b6b6bdc125c6b29dbd59f8cf99c54888caf9c124a8c2b9b912b8be99b51df99be2e10c8997c2dd4d9a81ec953ba9fdcc9132b1fbbc8f20c1f79c8b61d2e1c5c34fe2dda5bf5ba3baeeeb49b3b6cee725d3ae8edf13e3a9eedb0aeba7ded95dec96a8953a8c8de88d289c89c8891fa487b8870db483988304bc8188814f4fdc0b89038f0006028f01059802b000821492bfb9010beae530a410000c049701070008f2ef95ffa301a4befba68f0c87e783b3e704b9b6e8dad305b1d2bfbcef0ae3a6c3c3db08c6caacf1b3789a92989f0a9186a3cbd502c2d688f2c125f9f2a09905d7cdf6a78506cfe9cd89a10c81bdd1908d09e4e1babde50296b19fe4d10ccdb4bee4b904ff84a48ba502e2a88db8fd0893fc91bfe9098c97e8a28501bde7cdc8f10ca18fd5d6c904d2dfbafdb56bc7add0eb069d9bb1d7d70480bf9b85af09b2939f8c9b0aaaaef5eeb702dbfedb95a33fa2c4c2fb05f0f6c8c9e70289debb9d9d07bbb2bfa489059ed6a8d1e10ad0aaacd8cd06e9929fac830c9ae6a3b2ef08b3ce9686a52748980af401ed0007028701f402a900827fccdfbf010adbd22fc60f00080288010abb8ac3a0d70cb5feeac69302c7f7b7a18b04c2ebdec6c745c1a191f302c0b5c8b7af06b69e9782a708b192bea7e302bcd4d182c104b7c8f8a7fd08adb1c6f2f50aa8a5ee98b106aafbb0e3dd08a5efd889990c9bd8a6d49132dccc89cd23d8eeb695029ecd95dbd10694b5e4a6c9088faa8bcc850491ffce97b1068cf3f5bced0a82dcc487e50bfdd0ebada1068992fe87ff088487a5adbb0bf9eff3f8b310f499adef09f7b9dde99b0bf2ae858ed70284a6d1e9cf03ff9af98f8b0beecd8dd9e905d1b38fa503fbba81da9d05f6aea8ffd901f0bbdab701fce4e2fff309ec96f7cad12740b60acc030200890303038a029c00820195bb8e830109c8832e96028000081c010303030302dc0292008225d1eba70108f1e02cf50303008918002b0101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_52Block56 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨103,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block55 (.nil))
      18 792 0x3030e8105cc0082080009069f018203031cf305ff008203030883fff9cb6185ffabd76cd6ae9fef1fa4dde1fb018fc7bafcb74295eabec34de699b2db34c8f4e72cf5c8cded0185f7c7fff90191c7f6f4914496a6b69d0e85b3e0d96787b392e572d7e286fd25a691c98976d8d9f6b129a789b8bd34f7b8acd5018df9b7dee157e8c5899d0ab6f4cba91687a3bfc16f89a2f1cd019bcaa2cad34e98d28cdf59e98180f70cb7b0c3837cda8dddbf2fa8bd9fcb3af8ec93e30193faebc5ef1a889baef5738a9ae1817edac9d59931a8f997a55de9f8f0ab10b8a8b2b73cf9a88bbd270cbcaa409f01d9000602a6010831010ed804df008203030700030328d409931000052501c50481008201c9c6d687010f9aab3bc210000c24012cb408830082030325a203e300823280aad3010fb3c23acd18000c03da0132b306ed04000501cf01b303bf008201bfc3a8b755be92f34e9addeb01b0fcbea738b0bed3019b929f8f0193eeea8729e9d4c35b9ac4e101bdfca59d01b6d8f0954cd3dad101a0eed0fd36e9bbb92fc686b10192a7e6ed5faff3b501c291d3f101baee9ee950e989a501a583ffd13afeea8d33dbb5850196bd95c101c7ee85df5de8f09b56c5bb9301b9a79bcf40db9bfb01a3bcfcb7019c99c7af3294b1eb63c5a28901c6a782c501bf83cdbd54feb7f90186afa8971caa92d34ddb82f1270fc8b239a7030201bc000a028b0133e606c70082030327c403b5008201b6d6ed8b010fabdc38f219000a01e60165d3a9a111e5cf888519e5be888d10e5b1a9b117e582cae50ee4f5ec8916e4e4ec910de4d88db509a4d1de8724c4ffab08a4b3ffb319a4afde9706a3f8c28b17a3f4a0ef05a3dae3b716a3d6c29b22c68a9311a2c1e8f719a2b0e8ff10a2a48aa317a1f5abd70ea1e8ccfb16a1d7cd830da1caeea708e1c4bef919e1c09ddd07e1a6e0a518e1a2bf8905e0eba2fd16e0e781e104e0cdc4a915e0c9a38d11a0c2f3df08a0b6958310a0a5958b07a098b6af02e092878113e08de5e50fa087b6b7276ac10ccd03020089030329a9038b008201ad95b4d5010fe7e036f90303008901e000060b0103030303070500200101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block57 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨97,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 287 0xa38011bbbf7e10108a5e12cdb0a000c1c0102ca029d00822ac4dbff0107f3802cc3030300891400080e01070100070801061c0100000200050c010b0801070003030000030303032deb8fff17e3f1fb2e9da2d3189684cf2f81c7fb18faa9f72fb3dacf19acbccb2fcce3f919c5c5f52ffef6cd19f7d8c930e39bf51adbfdf13195aec91b8e90c533908bed1d88ede933c29ec11dbb80bd34a6c3e91e9fa5e534d8d6bd1ed1b8b934f1dfe71eeac1e335a3f2bb1f9cd4b7368897e32080f9df36baaab720b38cb336d3b3e120cc95dd3785c6b520fea8b1379ecfdf2197b1db37b7d9892704f4a127990302008925b997a36696c4872287c1ad0304e8af2788030300893db2d3db0104c6ec26e9030300890103008101d800370101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block58 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨97,1,false⟩],163,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block57 (.nil))
      24 664 0x19aefcbc504e1e0e1f506b88ca4bb09fefdbaeb09cac998a305b589ce8703aaa9e8f90aecc0b8a108e1e0d39302f5f5c6b104e6bb9a9b0b67b10cb53c000602a801288e038d008201a796efa5010facae369111000602a7010e03e70149c2e38d51c6b3e161cdd58969d1a5dd0191e3b9810199e789d501a9eeaafd01b1f1fbd14fc0a8fb57c3f9cf67cb9af76fceebcb0197e0feef019fe4cfc301afebf0eb01b7efc1bf5bbbb4d763bf85ab73c6a6d37bc9f7a701a3dc8acb01abdfdb9f01bbe6fcc701c3eacd9b61b8fac569bccb9979c3ecc10181c7bd9501a9d9d0b901b1dda18d01c1e4c2b501c9e8938967b6c0b36fba91877fc1b2af0187c583832593b0ad2d9781810197cca4ab270fb6f234c601b5000e02a00107a8b0eae302e493b4d30597e9e9bd53ccb3ad06cc80cac576dbe6f104bbb9c99f0299aaee9705de88d0c50ab3ede0b703bbf9f5bd0b5d8d0be4030200890303138c02e200825acaceb3010de98133b050000c01ea0101879bf9f743b796b30188d4c5ab44efe1e7018bc5dc9347e0f8cf018cfea7c74999c483018ddacda149f5e9dd018f9398d54baeb591019284afbd4e9fcbf90193bcfaf14fd897ad019ad7f3f556f390b1019c90bfa958abdbe5019f81d6915b9cf2cd01a0baa1c55cd5be8101a196c79f5db1e3db01a2cf92d35eeaaf8f01a5c0a9bb61dbc5f701a6f8f4ef639491ab01a7d59ac963f0b78501a98de5fd65a982b901a9ea8bd76685a89301aac6b1b1270cfb833281030201b8000b62010b5c0105c902c50082468586f9010bb0be30ff10000c1d01048302b70082018192f0d5010a93de2fca1100071d01062301b702ab008201aaefe3d10109b8902ea41000072201050601070003030303038f02a600826bafa9e30108fa962dd6030300891a002d0101000100
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block59 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨97,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block58 (.nil))
      21 179 0x3030bd806b900820303070b00051c0117f607e300825ff6e9eb010adbe7429a10000f018c01051f0121af04de0082019af3a2f1010dfe923daa11000a290107010103060003000b3e01c2b5f5d7010efbef3b870a000c2501299008de0082030324b603f7008201b5a7d68d010f929b3a18000f1901018dd3aa93010f999f38d00b000a2b01030303030700030334da05fe0082030327a303a0008201aafadb9b010ff7b83795030300892500290101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block60 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 278 0x303030305f9038d00824b85f4970108a5b32f9d14000b3401ea02e80300083401062e012b8d05930400052e01d902ff008264e9fadd0107c4dc2e820f000a2e0103ae02db0400082e012a98058300820303049202f9008244a5e3f3010789cc2dc30303008900000000030302ec02cd0082030307002c00060101039d02e4008203030303070b00050187015ea7f88501b7fbc5810180a7d2b30305f4e72ba50303008935f59dad0105cbd32b82030300897bc381b734f892f311d2dbd10305a1962a8c0303008901a8d0f3d56796a8d101b2cde3eb0305829129dc5000050e01c8e2f30104ec87298f0303008919d4dee90104e1c228ff0303008921e1aca90104d0c528e203030089030303032d003f0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block61 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block60 (.nil))
      22 426 0x802dc01209809d10400052401c3048d00823c89b0d7010caaeb36a50f000c250122cf0899008203031e9503e80082019ec9b4bb010cbbf034dd03031b000c028d011edf03cb008240d0beff010bcbb233a510000a02940106ae039c04000802b60127a806ee008203031df803bf008203037b89a387fb3af5f2efc73acfbc9edf7abcb5e6ab39dc98aca779c991f3f379a2dba38b398fab8ad71985d2febd58f2ccc68958cc95f5a118b8e5dced57d8f282e917c5c1eab5179f8b99cd578c84e19954ff86abc114ebd6938d14c59fc2a554b29989f113d1fbcfed53bef597b95398bec6d113858eae9d72fbe0828332e8afe9cf32c1f998e772aef2e0b331ced5a6af71bbceedfb7195989d933181e884df10f88ff8c550e589c09150bed2efa910aba2d6f570a1f4aadb308ec492a71084ec868d270affaa32ce03020089000001df00062301084b010fc603ae00820189b6b4ef010a97d731c511000a220128f206a1008203030b9103ab008262f2a7b10109d9ad31ab1800082901030304d102fb0082030307000303030306ec039400820191aabda10108d6fb2fe3030300892500290101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block62 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block61 (.nil))
      22 387 0x30312f709bb08000816010a02850116b107aa00820600060c010b029c01060296010601de018203031aa305e3008203037989e0dfcd5987e7e0a11983f5e1c97982a6c29d58f8f3a5c138f6faa69578f3b287bd58f1b9889148f0bcc8bb28eec3c98f68eafbaab748e982ab8b28dfcf8eaf08ddd68f8348da8df0ab28d894f0ff68be9dfa9748bca4faeb08b8b2fc9368b6e3dce748adb0c08b28abb7c0df68a7efa28748a5f6a2db38a4f9e38518a380e3d9589fb8c581389dbfc5d518948ca8f97892bd89cd388ecb8af5188cd28bc9088bd5cbf3688a86acc7288694adef08849baec37883c8ceed5881cfcfc14880d38feb270aefe43bff03020089000001da00082b0108e204ca008206000825011bf3058e008201c9d8c2c5010bc9b43a9d11000e2501070100051f011ce004db00820193c28dbd010c86a138f711000c1f0103031de204ab008201bfa1c79f010c9ea937b513000a240103031dfd0ad4008203031df104a300826fe8afe1010c8e8b3791030300891e00290101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block63 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],81,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block56 (.cons rankNinePacked7V6component_52Block53 (.cons rankNinePacked7V6component_52Block52 (.cons rankNinePacked7V6component_52Block59 (.nil)))))
      25 1269 0x303020008039d011fa1ee8ef12594d6a6c508f394be990ee5fcd5ed049cf3b4bd0a8fdbcc9115f5abfbb91be894938d1ea1a2aefd24948ac6d107f2c8dea50de5b0f5f9039ca7d4c9098f8fec9d14f4e09bc51ae7c8b3991de0fcbf8323d3e4d6d707b2a2eeab0da58b85ff02dc81e4cf08cee9fca314b4baabcb1aa7a2c39f1ce0b0df8f22d398f6e306b1d78eb70ca4bfa68b01dbb684db07ce9e9caf13b3eecbd719a6d6e3ab1adf999fa720d281b6fb04b0bfcecf0aa3a7e6a327e1b0dcc705cd86dcc711b2d78bef17a5bfa3c319decdbfb31fd1b5d78703aff3eedb09a2dc86af26e0e4fcd304ccbafcd310b28babfb16a4f3c3cf199ea7cfb91f918fe78d02efcdfee108e2b696b526a0bf8cd9048c958cd90ff1e5bc8115e4cdd3d5189ddbefc51e90c4879901ef829eed07e1eab6c1259ff3ace5038bc9ace50ef199dc8d14e481f3e117ddb5ffcb1dd09e979f01aedcaef307a1c4c6c724dfcdbceb02cba3bceb0eb0f3ec9314a3dc83e7179d908fd11d8ff8a7a56eb6bef906e19ed6cd09dad2e2b70fcdbafa8b12c6ef85f54f4cb807e203c90391000803cf010603cb0109e306eb04000503d1010503f40112d409f6008201ad8ccc990108f3d2448d11001006be010ff6b7ebb92aab80f7f92bd28cc8f512c4cf8db12fc7afbbe916b9f280a517e0fdd1a13295c6dde107e591ccc12299dad98123c0e6a9fd0ab3a8eeb927b6899cf10ea8cbe1ad0fcfd7b2a92a84a0bee91dbdc1e18704b084a5c305d78ff6bf208bd982ff09ccb2e9b32480fbf5f325a887c6ef0c9aca8bab15ac9bc28f2fe0e4cecf3187f09fcb17fab2e48701bb8ccabb1befd5d6fb1d96e1a7f70489a3ecb30589cf849f1fbe9890df20e5a3e1db07d7e6a69724dac6d4cf0bcd89998b0cf494ea8727a8ddf6c730baafadab17acf1f1e718d3fdc2e33388c6cfa31cc9a0b5d703bbe2fa9304e2eecb8f1f97b7d7cf12d0d8f9ed2d85a286ad2eacadd7a9159ef09be532a1d0ca9d1994938ed91abb9edfd501ade1a4910abfb2daf524f3fbe7b5269b87b8b10d8dc9fced2a90aaaba51182ecefe112a9f8c0dd2cdec1cd9d2097e2efbb078aa5b3f708b1b184f322e5fa91b30ca6d3f7e726db9d84a72882a8d5a30ef4eb99df02ae8cbbfd1ce2d5c8bd1e89e199b904fca3ddf52bf7cbc89712ea8e8cd306a3afaef14f34e206d203a403020089039600060601030306000303109a048b0082030307000303329d06fd00820303289503c3008201c29bc8f5010feefb39ee2b000a2401030335bb06a70082030327d103ac00823ac385d90110bcf038fc1a000a01e601128c9ef2c715b9f3dee302eee1fdab069cb6e9c71780df86d30187f8b8ff07e3a291b70b90f6fdd30ce7e1b3e11095b69ffd16f0dff8b577f9aae111dca1c7ed1589f6b48902bee4d2d105ecb9beed029ee6b69505ccbba2b10ca7e4fae90fd5b9e7850793a6caa10ac0fbb6bd119ca58ef514c9f9fb9116a0e4b19f27fde3cb0783a7bc830ab0fca89f01eee98bbb059cbdf7d70bf7e7d08f0fa5bcbcab10fca6f2b914a9fbded501dee9fd9d058cbee9b906e3a99fc70a90fe8be30be7e8c1f1276dbb0ce301c600065c011dcf039000825aac81f301109fee37da10000a5d01058daec5e10a80cde1f103a5b5bf9f0898d4dbaf04c5bffaa70ad5c6fdbb02ddc6f3e5059796c1ed089f9a83b70a8ab5ddfd0ad8e9d1bf0b71ed0cd80302008903032aa40387008201aec09d810110f39837a70303008957002f0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_52Block64 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 858 0x3031ef807e6008203030ca503dd00820303519eaba49d2ab49183b153939cddd92ca982bced56fcffd0d13092e5afe558f1f18a8d3287d6e9a11ed2c9d8eb6e9befd3ff20c7bb92a77090e18dbb24b19e859f73fac480b326a68fbedb75efb5b9ef2feec6de870984acbd9b31e3b897c30af99df6d735cd9b8abb0ee380e9cf37c28cc3f710d7f2a38b73d6a5aed54cec8b8de975cb96e8914ee0fcc7a50381b9bf8952cadfba9d04f6aaf8c554bfd0f3d9418ac3e3a31aa0a9c2b742ffb59cdf1c959afbf308e08debbd58a9b3e6d144f4a6d69b270894812fef03020089000001e100072f01d102e90300082f011f8407c100820303098e03d4008201b1dba6950107d4832fae19000b2a018a02db00820303070003030b00051c01ce03b4008236afd4810106c2e72d970f00081c010303030305b003b200822386a9ef0106b3812d84030300890000000019e98583010686bc2ce00303008925cfc8e101a7f2f8f57ee5d2970305d8c12be5030300893cffaeab57f9a6c765b6a2d50305b6f52bb3030300892af6b5e501059f822ae30303008914e0f9af010593cf2ad30303008946d6b6d70105819f2ab403037f000603970112c2828afb0e95cbe8af05bcdfa3970190a980cb1098d8edcf0beca2cb830393b685eb23cdbefd9f0bc686b2f70799d090ab23a7a2e5931efaecc2c7099cdd95cb04f0a6f2ff20fdf9c7e71cd1c3a59b088888c6f503dbd2a4a91fe9a4f9911bbceed6c505dedfa9c901b2a986fd1dbffbdbe51993c5b999018c8ceef121c695e6a518eda9a18d14c0f2fec123c9a2ebc51f9cecc8f916c48083e11297c9e19517fad4d8e913ce9eb69d0af5b1f18506c8fbceb915d1abbbbd11a4f598f108cc88d3d9049fd2b18d10fed980e50cd2a2de9903f9b6998124b3bf90b50ed5afe3b90aa8f9c0ed01d08cfbd5228a95f3890dc0db94e30994a4f2973bb8acff20f5c1a4b30b97b1f7b706eafbd4eb22f8cea9d31ecc98878706c4dfbcdf0298a99a931ea5fbeefb19f9c5ccaf049bb69fb324d5bf96e71bfcd2d1cf17d09caf830386e1d0dd23c0eac8911ae7fe82f916bbc7e0ad5db8b3b12197c1aae518bed4e5cd14929ec38124afa2fedb2082ecdc8f17aa8096f712fdc9f4ab239aceb0851eee988db90aa4ddaf934f04d1d029cb030200890303030301050081039b003f0101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block65 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block64 (.nil))
      23 394 0x30311ce0cc90082030318e0058c00820197fbf78d010aa2b836ed1b000901eb010602c101a004da008270ed89bf019ec3fc9b2d8aebd35ae1deaf72ada5fb01a08498d72ecb888f5ca1faeb738db49901a0e4a6f52fab96ad5d82898974cdd0d501a2a4c3b130ebb2e95ec2a5c577ce89cd01a5a4fca933ebebe161c2debd798ea68901a6e598e535ac889d6382faf979eeb4a701a7c5a783368c96bb63e389977baed0e301a985c3bf37ccb2f765a3a5d37c8edf8101a9e5d1dd38acc1956683b3f17ceeed9f01aac5dffb01c1b199a9270acad635ad030201b400102a01178b0c890400054901e204c500827b83f5eb010ac5a334d30f000c25010850011a8e04a8008201b3cab2b9010acad033c511000c250119fd0ad40082030319f304a3008201a8df8da7010abfb133a91900062b010629010582039504000a460119ca03ff008201b9aac4b70109b2a331d91100071d0105290118b803f30082019cfbaed10108fcd2319003030089000000000303049202fa00820303070003030303072a002a0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block66 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block65 (.nil))
      22 604 0x303020008028b010fda09a200827bae81e30107bcdf3fcb030312000c01df0111da098c0082030301beeaa4ab6debb0d1b759ddbcf3cf4fd6c384db1db3e1da9713ace7eba375d2b4a9bb6bcbbabac72bae9db58d21a7a3c6990d99afe8b10392b5f9bd47a394eaf93d9c9afc85298ea79e9d1f87adafa908d9c3bad1758689e7dd60f89689f556f19c9b8124cebaf0bd1ac7c181c906b9cda3e172e693d0ed32c8f6cbb328c1fcdcbf14b488fed70aad8f8fe34ebdee819f44b6f492ab30a980b4c326a286c5cf5cb8a9dc9552b1afeda13ea3bc8fb9349cc2a0c56ab2e5b78b60abebc897208ecec2dd270890e63eb401d1000e02d40106be04e100820303070900051d01148307d9008201b5e681f30108fcbd3cca0303008915000b02a901051f0115e106ec008201a2b995bb0109c7ab3b9c0303008915000a02840117a20689008201c3e1a7890109eebf39d3110009028e010a01eb01b105f9008203036ae3d081a12dc3bec5c529b6dbea8d62ca8acab11d90b3d7e556a3e2b8895296ffdcd114f6eea0f531c0c5d1876ad3f4b1ab66c791d5f329a7809a975aa0e9c3cb1d80d887ef18f3f5acb75287a48cdb35adf18cd36ec19fecf76ab4bd91bf2d94abd5e35e8e94ff9720ee83c3bb1ce1a0e88355f4cfc8a772bea6f8b9359e95bcdd3191b2e1a56aa4e1c1c924eb8acefd5dfeb9afa159f1d6d3e91cd1c5988d399b9cc89f72aecba8c36ea1e8cd8b3181d791af4dcbaec1c110ab9d85e52cf4f4b5f72709f88739ad030201d2000a2b0103030303070500061e0182030317d605cf008201c288b091010aa18538bd030300891800290101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block67 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨47,1,false⟩,⟨61,1,false⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 3962 0x30324ff86f18d0b9ed9a6d901f7d8da9112b185d7fd109cb1bcd920d5debac517aeddedfd27e88aebe910f0e19c9121aa8e99fd18838dcdb528bcbacba126a7e6affd0cc7b8e5c903a0b8998113d9e596ed1bf6bbd5e302968e8baf2388e8878709a8babcd30793e6a1af17cd939f9b0ea692d2d31edfbfd0bf07e89680e718a1c2fed30efac2b28b1fb3efaff71d9f9b94d303beedca9f24b1c7c5f70ad199fbc309e5a59f8f1a9ed29cfb10f7d1d0b321b0fece9f1f9caab2fb05bbfce8c726aed6e49f0ccea999eb1ff0da92b30690acc7ff278386c3d70da2d8f9a30b8e84ddff1bc7b1dbeb12a0b18fa322d9de8d8f5cda83e511968781d107ef86b58918a8b3b2f51693df97d126cd8c95bd1da68bc8f503c5ddfec116e88ef78927a1bbf4f51dfabba8ad049a8dddf90285b9c2d512bee6c0c10997e5f3f919d192f1e521ede9b0db088dbbe6a7298095e1ff0f9fe897cb0d8b93fca71dc4c0fa93149dc0adcb24d6edabb702d9e9a28d1393969ff909ec95d3b11aa5c2d19d22c299909308e1ebc5df10fec284d54f0497f92abd0392000605a10104dedc8df104a583e0a101c8f8f0ef018fa0c39f03c5c3b3b701b781a08b2fe096b5039fdbb49d0298baaac702e68386cd0588b5c8af0b03ffcd29f103020089089597ad870fd3b9d58b1ecffea593268ea0cd971fc5bde8ab2783e090af0a8096b3b711beb8dbbb22a5fcb1f329e49ed9f70ce0d4fcff149ef7a5830dd694c0971594b6e89b2490fbb8a32bcf9de0a703aea0c7a90aecc2efad19e987bfb521a7a9e7b91adec782cd229ce9aad105999fcdd90cd7c1f5dd1dbf85cc9524fda7f49907f9de97a10fb880bfa508ef9ddab910adc082bd1faa84d2c526e8a6fac925e0c1a8ed019ed5a3f1109b99f3f917d9bc9bfd1190d9b79118cefbdf9527cbc0af9d0389d4aaa113f19880d91bafbaa8dd2aabfef8e505ea92f3e92ba1bebbfd06dfd2b78115dc9787891d9ab9af8d20f9cac38f28b7eceb930bb4a38e9b12f2c5b69f0ca9e2d1b313e884f9b722e4c9c9bf2aa2ebf1c30f8aa19afb16c8c3c2ff25c588938701839c8e8b26bac7d69f01f8dbd1a310f5a0a1ab18b3c2c9af1c92d3ddb123d0f685b506cdaca8bd0e8bced0c107c2ebebd50f818e93d91dfdd2e3e125bbf58be5299b869fe704d99a9aeb13d5deeaf31b948192f71ef392a6f926b1b4cefd2a90c5e2ff4f03f48629cc03d1000517fc01f4fec0c705869ef1830ba8dfd1fb0eba8082b743b1ede303d4d29e9f09f792ff970d88b3afd3079de7c6910aaf87f6cd01eb90d48504fcb184c105ec9af3ad08fdbba3e939c481a103cae4b1dd038981cde5069aa1fea10cbce2df9967cb8c9501d7b4fb8104e8d5abbd0b8b968cb50e9cb6bcf108b1ead3af0bc38b83eb02ff93e1a30690b491df07809e80cb0a91beb18701cdc78ebf04dee7befb0ddad3d8f90285bc85f508a7fce6ed0bb99d97a905ced1ade708dff1dea302f5a5f4e12703e8f529b401c500060394012284c0e0b928889facb506a99ab2cd0cacf8fec92abfd1fab502dceeb4d10ee4abccc914e88a98c50dcfb29ccd13d390e8c91fdace80c125deacccbd168ac3b6c91c8ea282c52895df9abd32fbd4d903b4eafad709b8c9c6d315c086decb1bc3e5aac70beffc94d311f3dae0cf1dfb97f8c723fef6c4c31ce69ec8cb22e9fd94c7018af89adf078ed6e6db25a1afe2c72ba58eaec309c689b4db0fc9e880d721e2c3d2d327e6a29ecf06879da4e70c8afbf0e32a9dd4eccf02baf1a6eb0ec2aebee314c68d8adf0dadb58ee713b193dae31fb8d0f2db25bcafbed715e8c6a8e31beca4f4df27f3e28cd710fec6f30392edecf10996ccb8ed159e89d0e51ba1e89ce10bcdff86ed11d1ddd2e91dd99aeae123dcf9b6dd1cc4a1bae522c88086e168fb8cf906ecd9d8f524ffb2d4e12b8391a0dd09a48ca6f50fa7eaf2f112a9da98ef18adb8e4eb24b4f5fce32ab8d4c8df1ae4ebb2eb20e8c9fee72cf08796df058da3d0fb088f92f6f90e92f1c2f51a9aaedaed209e8da6e9239ffccce729a3db98e32ca5cabee14f03cdcd28e3038e000601e80106f09bacd109c9dad7b522908edbe70303c1e228c10303008903030a94cfc5c35fe8c1af0df6a4f18704c1bdecf305b9caac8f0c84e8c3fb099b9fd7d30fe6bdefbf038c87dfb509d7a5f7a106eddd8af90db8fba2e50eb187e28104fca0dded0292d7f1c508ddf689b104fafdaf990bc69bc78508dcd2dadd0fa7f0f2c91ff895e506eb96add10481cdc1a90accebd9950df2bae58b04bdd3e0f701d48af4cf089fa98cbb0997b5cbd70fe2d3e3c30cf98af79b03c4a3f38706e9f2fefd0db59196e90acbc8aac10196e1a6ad04bcb0b2a30b87ceca8f0ead9dd6852703a0f127e901e2000604df010ccad4cfd70190a18dd30b81f7fccb0ffae3b48707f0bed6b30ce9aa8def06a7e283a70ba0cdbae30ddd8396c102a2cfd4bd0c94a6c3b559f381b10982ed9d9d0dfbd8d4d907ba90ca910cb2fc81cd1081e0a49504c7ace2910eb983d18902fed08f850ba7caaaf110a0b5e2ad09deedd7e50ed7d98fa160eff1bf05d9dba8fb0fcbb297f30490fed5ef0cb9f8f1db7fc5afd70af19c9ecf0fea87d68b01f39eb8a906ec89efe52ac1e59d05a3ad9cd907dfe2f8b70cd8ceaff30f95848bd127038cf527ab0302008911e3bbb2fb04a0cdd1ef1b9b82b7970dd894d68b2e8a90bfcf20c7a2dec305c1c79cab29fee9e2df02d79a89f72794bcd0ab0c8ee18e9330cc83d4c71efdef96cb11bb81b5bf28b5b69ae71af2c8b9db2d9199dcf51fceabfbe904c8d0b9d12985f3808517b7dec28909f4f0e0fd20efa5c6a513acb7e5991e84f8b3f110c28ad2e527bcbfb88d19f9d1d78108abbd99852ce8dfdfb911e3849da104a096bc9531ecc689a924a9d8a89d09a3fce6852de19facb91c938aeebd0ed09d8db125cad1f2d91887e491cd22e0a4e0a5159db6ff992c97ebe4c11ed4fe83b50d86e9c5b931c48c8bed16beb0c9d508fbc2e8c91b9a948be30dd7a6aad724d1db8fff178eedaef305c0d8f0f729fdfbb7ab0ef89ff59301b5b294870c8df2e2df30cb95a99315c5b9e6fb0882cc85ef28b4c7efb31af1da8ea731ec8ef3cf24a9a192c304c7e28e9d298584d4d10dffa992b93cbbb1ad20eeb79af113abc9b9e52aa5fe9f8d1ce390be812f81e1e19b21bef4808f06b998bdf72af6bb84ab0b94fc80852fd29ec6b90ff0dfc2934f0383b9278204d9000a09bf011dd0eaeee307a3b0a0b70efbe5dc9f2d81d5e6b32685868fd70fd7cbc1ab17b080fd930182c6aee702ba91f8ff20c08283932898b7befb11eafcf0cf0aeead99f328f49da48730ccd2dfef1a9f9891c329a29096cd12f4d5c8a11acd8b8489049fd0b5dd31d6abb7c11ba8f0e9952381a6a4fd0cd3ebd6d10e8bb7a0e92c91a7aafd33e9dce6e51dbca298b916bfd2c1dd1297f3b107eacdaf9925f0bdb9ad0c91b08de12a97a097f531efd5d3dd1bc29b85b114c5cbaed532cbbbb8e905f0c69c9123f6b6a6a525ae81f0bd0f80c7a29116d8fcddf92bc28fcd2de29d91b117b4e2c3851f8d97feed08dfddb0c117e2d5b5cb01b59ae79f098dd0a3872793c0ad9b2096f0d6bf09e9b6889311c1ebc3fb2fc7dbce8f30ffa798a71ad1ecc9fb22aaa285e30bfce7b7b7058097e0db238687eaef2adebda6d714b182d8ab23b3faddb50d86c08f8914def5caf132e4e5d5852be895fea915badbaffd1d9390ebe506e5d69db915e8cea2c333eebeacd70793c98fff2599b99a93349cb19f9d1deef6d0f12cf1eed5fb4f02d7da268e030200891bf3e1d095208de38f8128c1e68cd92cdbe7cbc50bc490c8c10fde9287ad18929585851cac96c3f120feccf6b92598ceb5a52dccd1b2fd31e6d2f1e910cefbeee514e8fdadd11d9d80aba921b781ea9508b793aafb0cd194e9e7158597e7bf199f99a6ab2ea1a0e0c732bba29fb304d5c6dfeb08efc89ed70dc1fed19f11dc80908b1a90838de31eaa84cccf33ac8c86eb01acaf88b709e0b2868f0dfab3c4fb17d7d59de71bf1d6dcd324a5d9daab28bfdb999707a88496930bc285d4ff13f688d2d718908a91c31ce2c0c48b20fcc282f729b0c580cf2dcac6bfbb0cb2efbcb710ccf0fba31980f3f8fb1d9af5b7e7049b86f8cd08b588b7b910e98bb59115838cf3fd2a8594ae992e9f95ed8539baadbd04d3bbeca909a5f29ef10dbff3dddd15f3f6dbb51a8df89aa12f8fffd4bd33aa8193a905c4a5d3e109dea792cd26f89790d32b9298cfbf33c69bcd9701c6becee316c8c688ff1ae2c7c7eb2396cac5c327b0cc84af0eb0ddc59512cadf84811afee281d91f98e3c0c50698f581ab0ab2f6c09727cce6be9d4f02c8d025bc0302008924ddfbcb1deff998bf229feac8e70984c0dc9b2fafbed9df169494ed931ac4869dbb01a8dcb0ef1ff7f6838706dccc96bb0b8cbdc6e328d7d8e3d7189c91d7db35e7acf4cf03b0d99bb720fbf4b8ab2fe1c286e516c6989a991af689cac101dadfddf52885dddbb90eeab3eeed139aa59f9530e5c0bc8918ce9584e13699b0a1d503e2dcc8bd21adf7e5b110f2b0d9b52ebdcbf6a932edbda6d119d293ba85218e808a9907f2d69dcd0ca2c7cdf529ede2eae919b29bdeed16f1f2a104c6e3a2c92291febfbd09fad3889527c5eea5892bf5dfd5b112dab5e8e5029eeedce91fea89f9dd2499fbaa850afed1bdb919e49f8bf348f59fa704f8e6cfcf22c481ecc31288bae0c72fd3d5fdbb3483c7ade31ae89dc19702d0f289ef209c8da6e324cbfed78b0bb0d4eabf31dbd2e88318c0a8fbb71cf09aabdf03d4f0bf9312babe8dcd3085d9aac134b5cadae91b9aa0ee9d0aded9e2a128a9f4ff952cd9e6afbd13bebcc2f122a48a91ab0988e0a4df0db8d1d5872b83ecf1fb0382f5b6f520ce90d3e92fb3dea2a34f02bf9725a20302008909b900050101032ccfd88ef30beecdcbc703c697ffaf1bfeecf6c323e6d6d5a70385cc91fb33f6f680a31395ebbcf71294d3e28f2acda8d9a322a4f38d8b01c3e8c9df09abd2a8c321e4a79fd719bbf1d3bf31f4c6cad321c481a8fd62f6e5d131d4a0d3f910f39690cd18daffefb13193d4e6c528eb9f9aad088a94d7810788fcfc991fc1d1f3ad17999ca7952fd1f19ea937b9dafd8d16d8d0b9e10eb09aedc926e8efe4dd0bacd3dd9123e5a8d4a51bbcf3888d33f5c7ffa102c3d2a3c51afca79ad912d3f1cec12b8cc6c5d52a8baeeaed09aaa4a7c10181eedba919bac3d2bd21a2adb1a141a2edf531b2ccdc9d10d1c298f120fcf79b18d9d1eeaf10b19ca29728e9f199ab30d1daf88f0ff0d0b4e307c89ae8cb2080efdfdf1effd884f737b8acfc8b2f8ff7aff30eaeececc71696d6cbab2ecfabc2bf26a6f5f6a705c5ebb2fb2eaf85cbe50dcdfb88b905a5c5bca11dde9ab3b525c684929904e4f9ceed35d6a3bd9514f598f9e904c4d3d8931cfda8cfa714d4f3838f2d8dc7faa31cdd82d8cd3595d7cfe124e592ae8b4f02a79524bd0302008901050081039700590101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block68 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block67 (.nil))
      40 2765 0xa03a00100000fd9caec931ac2f9c9a713e2b4958f0298c083e31bf486e7870aaa92d5db03c9cda1c30eb2fbfed717f5dbeeaf06abe7dd831bfec597ab0ab4d185ff07dcf4fae312c6a3d7f70be5dea3df16cf8d80f30dea92f89d18d3c1d5b111f2fca19929888fed1a84cef39108badae1e501da95adcd0cc3c48ae11686a3fab904bcafe98d1a8f8da3b508c599928905edbd86ed10d6ebe48109f6a6afe914dfd58cfd0a8ba390b114f4d1edc50e948cb9ad18fdbb96c116a5df8ba504dbeaf9f91aaec8b4a108e4d4a2f512a7b492cd5dc081a116b09dbbc904e6a9aa9d028ecd9f810cf7fbfc950697b6c7fd1180e5a591089beb9cbb138599f9cf0ca4d4c5b7178e83a2cb14b6a797af02ecb3868318bf90c0ab06f59caeff10b7fc9ed71ba1aafbeb14c0e5c7d302f6f1b6a71f95ab8b0b88c4889f04a7fed4870f91adb19b06acb3a8c51195e285d90ab59cd1c1159ecbaed512c6efa3b97cfb928d16cfd8ccb50585e4bb8918d48da0f3078a998fc729d3dbaf0b9382b8c302ae88afed0d97b78d8104b2bd84ab4f05c1cf33e8038e000d12b501820303070003032cc0c49d0105d5c231b60303130006039601099cfbf08919fb988ee51c84ace0bd0dafa593b902ecc6e9e513cae388c115d3f7da9906fef08d9515bf80c8fd06e9f8fbf908f38dcdd119d1a9ecad0f8ecbc2d939c3f5d502c2d8c7ad13a0f4e6890bf6b0ffc71cd4cd9ea31edde1effb1088daa2f705c5fbf9a316a49897ff18adace9d709d8a59cd31898b5d8bb09c3ae8bb70bccc2dd8f1caadefbeb11e880d2970392f98593059c8dd6eb15faa9f5c711a99b9ec302d493d1bf04dda8a39715bbc4c1f30af8e6989f1bd782b6fb1de09788d30f8b8fbbcf1dcb9ff7b70ef698aab310ffacfc8b02aaa5af87179aeaf19308c5e3a48f0acef7f5e71bad9494c31482d0ae8105adc8e0fd07b6ddb2d51894f9d1b10dd29ba7dd1eb0b7c6b90186a8acb111e4c4cb8d71b19b9511cfcdb9f113d8e28bc90583dabec519f4a080d10b9f98b3cd0da8ad85a51e86c9a48116dc85bdbf0886fdf0bb0a9092c2931aeeaee0ef10abd0b79b01d6c8ea9703dfddbbef14bdf9dacb0d93b5f4891df1d292e547c2f8dd11a5df97b909fb9bb0f71ad9b7cfd313aef3e9914f05e5c331a2038e00080f81010303030305000000018ec79b9d019894c1c132dc95eb0306e7e92ff40303008973c6ad9f50b6af8301ab8390d10306bfcf2fbd030300891c9faf810106a3832ee5030300891282d8bb010695b02ed403030089388d9b830105ffb12eb203035f000603960138a4c58f08c1a2a0f318d39dd8bb20dc9bb49f24a2d0e59307c58fa6f717d78adebf1fe088baa322aaaaf19b05cce9b2ff15dee4eac71de7e2c6ab21ae97f79f04d0d6b98314e2d1f0cb1cebcfccaf0ebceeeda116c5ecc98501f1a8e6cd09faa6c2b10dc0dbf3a515c9d9cf897595ecd108fe93c8b50bc8b5ffad13d1b3db9123e3af92d90785edd4bd0acca385b112d5a0e19522e79c98dd0689dadac105dfc4a3c50de8c1ffa91dfabdb6f1019cfbf8d504e3b1a9c90cecaf85ad1cfeaabcf520e8fed902eb8bb5d10af48991b51b8684c8fd238f82a4e101eef8bbd509f7f697b91a89f1cf812292efaae513e48ecbd71bed8ca7bb0798c8c5830fa1c6a0e712e7fbd1db1af0f9adbf069cb5cb870ea5b3a6eb10efd5dde318f8d3b9c704a48fd78f0cad8db2f30ff3c2e3e717fcc0bfcb03a7fcdd930bb0fab8f721e8d8f3e9058b97b5cd159d92ed951da690c8f920ecc5f9ed048f84bbd114a0fff3991ca9fdcefd0dfb9cefef16849acbd301afd6e99b09b8d4c4ff1ff0b2fff10392f1c1d519cacffcc74f05c6b42dbf0302008903030303018c87bba301f99ed28f03d3ccffe704c0e496d308e2d888ef09cfef9fdb0baa9dcdb30c97b4e49f0cce80afd554e096c102af8ec499039ca5db8507be99cda108abb0e48d0a85df91e50af2f6a8d10a8583b8b90af29acfa50cccc8fcfd53a8e3e904f59cd68505e2b3ecf107bce29ac908a9f9b1b508e0c4fceb09cddc93d70ba88ac1af0c95a1d89b03d0de9ab704bdf5b1a30698a3defb0785baf5e707bc86c19d08a99dd8890a83cc85e10af0e39ccd0ba7aee8830c94c5feef0ccb91caa527058cde2cc40302008909fddfbcf90ac18492dd0bc7cdbea50c8af2948901dba5a29d029ec9f88103a593a3c903e8b7f9ad0aca8cb3cf0b8db189b30c93fab4fb0cd79f8adf02a7d298f302eaf6eed703f1c09a9f04b4e4f0830be2e6a0fb0ca68af6df2cd083c76ff4d9ab03c0ac869f0483d0dc83058a9a87cb05cdbeddaf0caf9397d10cf2b7edb578fcfa9d01bca1d081048cd8fcf504cffdd2d905d6c6fea10699ebd4850cfbc08ea73ee0c5ab01c5a9f0f30288cec6d708eaa380f909adc7d6dd038f97f29f2704f5db2c98030200891ddf9fc6851cf2b6cad11b98e4d3e91aabfbd8b5168beeefb1159f85f3fd13c5b3fd9512d8cb81e106e58dc28905f8a4c6d5049ed2cfed03b1e9d4b926f89d82d5268bb487a124b1e290b923c4f99585238ec4d7ab22a1dbdbf720c889e58f1fdba0e9db1bbb9480d71aceab85a318f4d98ebb1887f093870c94b2d3af0ba7c9d7fb09cdf7e19308e18ee5df04c181fcdb03d49981a701fac78abf018dde8f8b0686cee2d70599e5e7a303c093f0bb02d3aaf5872699dea3a325acf5a7ef23d3a3b18722e6bab5d316f2fcf5fb168693fac714acc283df13bfd988ab0f9fcc9fa70eb2e3a3f30cd991ad8b0beca8b1d70bb5f3f3fd0ac98af8c908efb981e10882d086ad03e2c39da902f5daa1f5019c88ab8d2f9fafd91ca2a287a11bb5b98bed19dbe7958518eefe99d114cef1b0cd13e288b5991288b6beb1119bcdc2fd10e59985a30ff8b089ef0e9ede93870db1f597d30991e8aecf08a4ffb39b06cbadbcb305dec4c0ff05a89083a504bba787f102e1d5918901f4ec95d501beb7d7fb51cedcc71b9a9eed4f04e2ef2bdf030200890b999a9acd019887a3c107fc9dade90baea8b2fd01c2a3d4a104f4aed9b50bd8c4e3dd01d7b1ecd103b0b7af9b06e2c2b4af13bac2b703c5c5c7cb078cdee58f0abee9eaa303efe1f8ab07a1ecfdbf01928fd4d704c49ad9eb0ba8b0e49301a79ded8704eeb78acb08a0c28fdf01d1ba9de70583c5a2fb06dccae5c50a8ed5ead903bfcdf8e106f1d8fdf50ab8f29bb937dfa4ad079bf5aed50ace80b3e90ca785f6b302a5f2ffa7098a8989cf0cbc948ee361fbd58d049486daa105ed8c9ceb2704d0f92bc30302008913e0f7dca927c5f4f185268fe1eadd10f4d1cfd921eda8d7e50cd298bce10b9c85b6b91f8182cb951585fd9efd28eafab3d927b4e7adb11299d792ad2392ae9ab90df79dffb50cc18af98d20a6888de915d8c080a73dafe5a32887aa8edb12ec99f3d723e4f0fbe30ec9e0e0df0d93cddab720f8caef9316fdc5c2fb01e2b5a7f72ca2a1cf14919fb6ab2589f6beb70feee6a3b30eb8d39d8b229dd0b1e719c7d0c8a304acc0ad9f02f6ada6f716dbaabbd327d481c3df12b8f1a8db1182dea2b324e7dbb78f1aecd68af705d1c5eff3049bb2e9cb1880affea728f98786b313ddf6ebaf12a7e3e587268ce0f9e31bbf98eca106a488d19d04edf5caf518d2f2dfd14bbcb7fd14b0b9ccd912faa6c6b126dfa3db8d1ce49eaef507c98e93f10692fb8dc919f7f8a2a501f0c1fad115d5bf8fad149fac89852884a99de11db6e1909f089bd0f59b06e5bdeef31acabb83cf02c384dbfb16a881f0d714f1eeeaaf28d6ebff8b1e89a3f1c908ee93d6c507b880d09d1b9cfde4f910cfb5d7b724b4b2ec9319e6eaded14f04b7bd2b8c030200890e98004d0101000100
      (by decide) ⟨140, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block69 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block63 (.cons rankNinePacked7V6component_52Block62 (.cons rankNinePacked7V6component_52Block66 (.nil))))
      21 771 0x303020008039c0110f9d6ee9d0381d7fb915a8bbb950caabdeea513abd7a1bd05b3d8aeb1038c8beeb50edcbea1c5188fd887fd0a97d994f107f08cd4f513c0bf888579a795810cc9d9c8910aa28d889515f2bfbba50ef6c081df7ec18ed3189fa5f4f30aa7a781e711a8c0b4ff03b0c1c1f30188f581f70cd9a7b587168cc19bbf0894c2a8b305ecf5e8b711bda89bc718bec1cedf0ac6c2dbd3089ef69bd713efa8cee70af092a8e316c0c4dbf31498f89bf706a0f9a8eb0da292dc8318f2c58f9316caf8cf9708d2f9dc8b128693c2c3048e94cfb701e6c88fbb0db6fac2cb14b893f5e306c09582d70498c8c2db0fe8faf5eb08ecfbbca514bdadefb51295e1afb9049de2bcad0b9efbefc516efaea2d514c7e1e2d906cfe2efcd1082fcd685028afde2f919abe2c9990bb3e3d68d12b4fd89a504bcfe96990295b1d69d0de5e489ad06e9e4cfe712ba9782f71092cac2fb029acbcfef099be5838714ec97b69712c4caf69b04cccc838f1798fdefe509a0fefcd906f9b2bcdd12c9e4efed0bcde5b6a7179e97e9b710a298aff14f01cc870b9c0494030200890394000604010600030301fa9e27f400820303000003e5d0d4b904d59abdbd06b4ae8fc507a3f7f8c90bd1e985dd0cc1b2eee10ea0c6c0e90f9090a9ed0fc7f59eaf10b7bf87b3019485bbeb0283cfa4ef06b1c0b28307a18a9b8709809ded8f09efe7d6930587a3f6fb05f6eddfff07d681b28708c5cb9b8b0cf3bca89f0de38691a30fc299e3ab10b1e3ccaf10e9c8c0f156c58ca502b5d8dead03a5a2c7b107d393d4c508c2ddbdc90aa1f18fd10b91baf8d50bc99fed970cb8e9d69b0e97fda8a30f87c791a70fbfac85e910aef5eeed10e6dae3af2704b5b94489030201d900092701820303050000000700054401e509c1008201a2fcab9b0106caf941a31000160181010a320158ed49ad0082030302ab9922d30082000003030c9909f3008201c8c89bdf0106c1f943fb24000e1f010edf09e0008201a6a6a48b0107b0ab42f511000c1e010303128309c4008255e1f2d90108c1d741b8030300891600270101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block70 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 4325 0x10d2d5b2d103c0c6d5ed159cb7c9a5088aa8ecc11eaffbf6cd119ded99e922f9de8da115e7cfb0bd0deabad1c558abf4e112b49ce89905a28e8bb51bc7e195c10eb5d2b8dd2091c3ac9512ffb4cfb10cb6ada0ff2ba4acf19b11808fb7d303ee80daef1a93d3e4fb0d81c588971eddb5fbcf11cba79eeb09ce92bff328bc92908f0e97f4d6c70185e5f9e317abb983ef0a99aaa78b1bf59b9ac30ee38cbddf03fddcfddb22ebdccdf708c7bf94af27b5bee4cb11db83c1d704c8f4e4f316a4e5d8ab0992d6fbc70195c29ccf2083c1eceb05dfa4b3a324cda483bf0ef2e8e0cb01e0da83e713bccaf79f06aabc9abb2be1c399891ecfb4bca504ab9782dd239996d2f90dbedbb0852cccd3a11288bdc6d904f6aee9f528f9a8b7fd1be799db9901c2fca1d120b0fbf1ed0ad6c0cef929c4c09f950fa0a2e5cd028e9488e927c59b87b71ab38caad30eeef18b1efceec1a709a2b39eb32890b2eecf0dec95b5875a86d8a326918dd6f118fefefa8d2adaefedc51dc8e190e116ffd9e2af09edcb85cb03a4c3d7994f0485802aa60302008901bd89c99104dbf6fdb50b99d1e5fd0eb8bf9aa10185f298d504a4dfccf90ae2bab5c10e81a7e9e5089dc2c2970bbcaff6bb0393d2dbc306b2c08fe707e6ab91db0b8598c5ff02dcbbab8705fba8dfab06f7fcb0e30a96e9e58701ee8cca8f058cf9feb306c0e580a709dfd2b4cb01b6f599d304d5e2cdf70dd8b5a9e90290eadacd08cec5c3950bedb2f7b90da19df9ad01d9d3aa910897ae92d90bb69bc6fd05d2b69faf08f1a3d3d348c6b8db03e7b3ecff0cea86c8f101a2bbf9d50aa58ed5c72703f9be2a8d04d900060395011cfda28eef28d2dc84b312978ddddb1decc7d39f2ab1a78d9308a09ef0f71fcb92dbff2ba0ccd1c317b2eef7fb2388a8edbf0cccdac6e718a294bcab24e6f3f69f02d5ebda831a80dfc58b25d699bacf14cdd5acc120a38fa28509e7c0fbad15bcfaf0f12281daaae52dd794a0a9179bc5f9d122f0ffef950f83a295cd1ad8dc8b91049d8de4b90ff2c7d9fd1cb7a793f1288ce189b511d192e2dd1da6ccd8a103eebbe7e50fc3f5dda926eee9c8b104dde1ac9511a2c0e6891cf7fadbcd06bcacb4f51291e6aab92c8acae2d109f9c2c6b521a4b6b1bd2cf9f0a7810bd88dcf9517adc7c4d971f99e810cc7b393c529a5b197970794a8fafb1ebf9ce6832a94d6dbc708f2f483db14c8adf99f2bf3a1e4a709e299c88b23dafe80a301c9f5e48718f4e9cf8f24caa3c4d303a8c0ece70efdfae2ab26a8eecdb30497e6b19720f5e4b4e92ccb9eaaad168fd083d521e589f99943a7a1ad0c98e196f123c3d581f901b2cce5dd1e90cae9af29e684def313aab6b89b1efff0addf0df7ac9fd119cce6959508c4a287874f03dda029ba038f0006039701168e938ee92be3ace1a528dab7a89d0ffca89cd91fbfd6fd8506e1c7f1c103d8d2b8b919adec8af503efb5fbbd19c4cfcdf916bbda94f12c90f3e7ad0da0f9e9d922f693bc951fed9e838d078f8ef7c92993b08fe710b5a184a30dacabcb9b2381c59dd70491cba08319e6e4f2bf16ddefb9b72cb3898bf316f4d2fcbb2cc9eccef729c0f795ef10e2e88aab20a696ead707c887df9304bf92a68b1a94abf8c720eac1b3e3088cb2a89f0583bcef971ad8d6c1d32a9c85a1ff11bdf696bb0eb580ddb3248a9aafef0ecbe4a0b724a0fdf2f3219888b9eb08b9f9aea717fda88ed32dd2c1e18f2ac9cca88711ebbd9cc305bcb5d6e11b91cfa99d1888d9f0952dddf3c2d10eedf9c4fd24c39397b921ba9ddeb108dc8ed2ed21d181a1b508f2f295f105e9fcdce91bbf96afa52b82c58fd112a4b6848d0f9bc0cb8524f0da9dc118c1d2d7df2e96ecaa9b2b8df6f19312afe7e5cf21f396c5fb099587bab7068c9281af1be1abd3eb0fb2a48e892587bde0c521fec8a7bd09a0b99bf92ba4dab49712c6cba8d30697c3e2f14f03d18129980391000608830102d1b989830103af8228bf030300891b98effc8128d7e39ddd12ef86d29520adf9f3f1029bb3febd0fdaa7a0992ad88de3d107b0bdf6ad0186ff92b50ec5f2b49129c3d8f7c9069c898aa518f086a3f126aef9c5cd10c69cfa851e85909be124e4c9eccf01bcf9ffab1cbae0c2e329f9d3e4bf0be78def8b19a68190e703bda4c59f10fc97e6fb0ad2d983831891cca4df02a8efd9970fe7e2faf322bbe094bf2ffad3b69b1a91f6ead327d0ea8caf0795babeeb14d4ade0c72fd294a3ff0caac4b6db1efec1d0a72cbdb4f28316d4d8a6bb2493cbc8971dea8ce49f2ba98085fb15c0a3bab322ff96dc8f04ecd0e6db12abc488b72da9aacbef0a81dadecb10e194afb91ea087d19508b7ab85cd15f69ea7a928ca9bc0f505a2cbd3d120a0b297892ddfa5b8e527b5e6d4ed048e96e7c91f8bfdab812ccaf0ccdd0eb8aad7a91bf79df985068ec1adbd13cdb4cf991aaceea08727ebe1c1e3128384f69b1fc1f897f701afb2a2c30eeea5c49f29ec8c87d706c4bc9ab30da3f5eba11ae2e98cfd04fa8cc1b512b8ffe3911998b9b3ff26d7acd5db2db6e6a6c94f03a4be2894030200891cc8858102c786bda5079c83aded09c6c1e69104e7db8685079299bea90be796aef10e91d4e7950fa6f483a7019e93c28b05f390b2d3089dceeaf703bee88aeb05e9a6c38f0abea3b3d70ce8e1ebfb0cd58e8cf30effccc59703a1aabc9f05cbe8f4c36d8294b70397c0ccdb07ecbdbda30a96fbf5c70bac9b91d90dd6d9c9fd01f8b7c18504a2f5f9a90ff7ae92dd01eecdd1c106c3cac28908ee88faad0a83a896bf0cade6cee34fc4c5eb02fa82fe8f048fa29aa106b9e0d2c507ceffeed727039ab027ff030200891ff89cf9fd1ed5ecaee91c918b98c11aeedacdad14c2e7d5c913a0b78ab510dbd5f48d0fb9a5a8f92fd88db4a12eb5dce98d2bf0fbd2e52acecb87d124a2d88fed2380a7c4d920bbc6aeb11f9995e39d1ec7fdbdd31da5ccf2bf1ae0ebdc9719bebb91831392c8999f11f097ce8b0fabb6b7e30e8985eccf2ea7edf7f72d85bdace32ac0dc96bb299eabcba722f2b8d3c321d08888af1f8ba6f2871de8f6a6f31be7bec4ff1ac58df9eb1880ace3c316ddfc98af10b289a0cb0f8fd8d5b70ccaf7bf8f0ba8c6f3fb2bc7aeffa32aa4feb48f27e09d9de726bdecd2d32091f9daef1eefc98fdb1caae7f9b31b88b7ae9f1ab79f88d51994eebdc116d08da79915addcdc850f81e9e4a10ddfb9998d0b9ad882e509f8a7b7d12a978fc2f928f4def7e526affde1bd258dcd96a91ee1da9ec51dbfa9d3b11afac8bd8919d897f1f51986ffccab17e4cf8197159fedeaef13fdbd9fdb0dd1caa7f70caf99dce309eab8c6bb08c887fba707f6efd5dd06d4bf8ac9048fddf4a102edada98d029c9583c379e4b8af28cc92e54f0390ca27d607fd000a09bf0133f9e7fed52bf7fd8ee11bf4a7aef913f2bcbf85209cd0e881189ae5f88d08979098a515a5a8b12d95cd93992593e2a3a515908cc3bd0d8ea1d3c919b8b5fcc511b6cb8cd101b2f5ace92de4b595b529e3bfddbb21e1d4edc711ddff8ddf09dc949deb1686a8c6e70e84bdd6f332b492cfcb2ab2a7dfd722ffa4f1ff1afdba828b0af9e4a2a302f7f9b2af0fa28ddbab07a0a2ebb72bcff7e48f23ce8cf49b15b6ef9b870db584ab9331e4d9a3eb29e2eeb3f701d9d884b32e8b97ecff1e87c28d971685d79da30ed2d4afcb06d0e9bfd72b80beb8af22fed3c8bb2fa8e7f1b727a6fd81c317a3a7a1db0fa1bcb1e70ba0c6f9ed039edc89f927ceb182d11fccc692dd2bf6dabbd923f4efcbe513f199ebfd0befaefc8904bcac8eb130edebf6fd20ea96979518e8aba7a12592bfd09d1d90d4e0a90d8cff80c1058b9490cd018a9ed8d32dbbdec19f1db888e1b715b69df1c321e0b29abf19dec7aacb09daf1cae301d986daef328bbbfbb52a89d18bc11a85fbabd9128490bbe50e839b83eb0681b093f70280badbfd4f02e3ad26e0030200890abd8894f31bd7c796a707f2e6dbef198da5dda302dea3e9e713f8e2eb9b1482b0e311aec1b29729bab9d0ef04bb9a958326f09897eb01f0f8dbff21dbd5a5e332f694a7971f91b3ecdf30abf2ee931deca3909d2f86e291d11ba281d7992cbcc0d8cd168dbee59127a7fde6c513c39dac8d24dddcadc106cff68ef917eab590ad0485d4d5f515a093d7a9358af0a18d108bd0e5a132c0cee8890dc1afac9d0eb0fac9d11fcbb9cb850be6d990cd1d8198928106d2969ec517ecd59ff90487f4e5c115a2b3e6f52daeac85cd08af8cc9e12ae48accc905e4eb90dd25cfc7dac150a89ed52385a6a1bd349fe5a2f121e095c4fb32fad4c6af1f95f48bf730b0b38dab1a81b199ef2b9bf09ba317b78fe0eb28d1cee29f0ac3e8c3d71bdea7c58b07f9c78ad31994868c8702e58498cb13ffc399ff1ae2dfc711b5a1e0fb358fb0c0a510909184b932c58f87a10dc5efcbb52db0cc959908b1acd9ad2ae6aadc9505e78ba0a929c199ffd304c1fac3e726f6f8c6cf01f7d98ae325d1e7ea8d52c8aea124acd78dcb4f02d3e1268d03020089359edebaed1b9681a5d91deb8c84f103e2aeefdd25eaaca2b90be1cf8da50eb6d9ecbd2b94c1e0e90781c7f1d123dfafe5fd26b4bac5950cabddb0812eb3dae2dd14aafdcdc9178088ace133ddf0a18d0ba69f91e3288487868f2ad991e5a710d0b4d09332d8b282ef18cfd4eddb1ba4dfccf3019c82b7df13efcdd28730cdb5c6b333a2c0a5cb1999e390b704bb9bb9d3219983adff23ee8e8d9709e5b0f8832582aad2cf0af9cdbdbb0dced89cd32aacc090ff15cdf8ba9b32abe0aec73580eb8ddf1af88df8cb2dcbd992f313c2fbfddf169886dcf732f5eed1a31e97a6fabf048ec9e5ab06e3d4c4c323c1bcb8ef31f0b0b38517e7d39df11abcddfd893480e7f522bbfe9ad108b3a185bd0b88abe4d527e693d98103d399e9e920b181de9523868cbdad08fdafa8992b85acdaf510fccfc5e113d1daa4f930afc299a507f7f189fb24d5d8fea727aae3ddbf0da286c8ab2faa83fb8715a1a6e5f317f6b1c58b34d499b9b70c9cc8aa8d28fab09eb92bcfbafdd111c6dde8bd1ff5d1e2d305ecf4cdbf149be8c7d54f02ca8025f209b5000a0398011fcbec87851cdfdedad11787c481e9149bb6d5b505fef3f7b10392e6cafd36d4abacd533e89e80a10bfee392c90992d5e69503babb8dad4eade0f92bcbcabdb528dfbd91812387a2b899209b958be51ee58eb5cb1bf981899716a0e6b0af13b4d983fb059896a5f702ac88f9c335edcddb9b3381c0aee70b9885c18f08abf894db02d3ddbbf33981afc9ff2ae4ecebfb27f8dfbfc722a0c4e6df1fb4b7baab1d97d392d71aabc5e6a314d3ab8dbb11e79de18703cadb83835ecdd6cf34a092b8a731b4858bf309caca9e9b06debcf1e70186a298ff37b3f4a78b2997b1c98726aba49cd320d389c3eb1de6fc97b71cb0f5c19d19c4e894e913eccdbc811180c08fcd02e3fdb1c93991cfbfd533b9b4e6ed30cda7bab908e3eccce105f7dfa0ad1fc4c7c536cd96d5d128b0d3f7cd25c4c6cb991fecabf2b11d809ec5fd1bca97efe318de8ac3af1385efeac71099e2be9301fd9fe08f38aaf1ee9b32d2d795b32fe6c9e8ff2eb0c392e52bc4b5e6b125ec9b8dc923808de19521ca878afb1eddf9dec71da7f388ad4f02b196258b03020089039200050101030888cff081c506d2a6b8f2b903e5d3cad4a102afaa93c5951ec1e6c0a5991d8bbd89968d1a9eea9af7f518e8c0e3e8e906bca6a88bc30585fcf0fcb70299aa82de9f6380cbcf931cf5bcf8af971bbf93c1a08b18d2c0d381f3179c979bf2e703a3d3989fbf01eda9e190b322a2e2b39ddb20ecb8fc8ecf19dce9e8c39318a6c0b1b48715b9edc395ef1483c48c86e301d7a9d0a9bd2180999ab120d6b8eba7d91fa08fb498cd1890c0a0cd9116da96e9be8513edc3fb9fed12b79ac490e10b8088b3bb21f6e291cfef1f8a8fa3b1d71dd3e5eca2cb0ba7cbb0c5a509f1a1f9b6991ae792fe84b32705f805a405890302008903030501f6005a0101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block71 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block70 (.nil))
      42 2834 0x30334e487eb0104c4b632a00c0006190136e0ab893496abf50197af85b70304cba1328c130006100132ac97e10104caa431e303030c000603990109bfb7db9516a1cdf2e10ecca2d1b91baeb8e98518e5f8be8104aeb7858d1df2e3b4a509bba1fbb11699a2b39901e1e0faa51ba68da9bd06eecbf0c904a68bc5c51188a1dd9109b2f6bbe916958cd3b50bf9abf6fb18dbc28ec7118696ed9f1de8ad84eb1b9fecd9e706e8aba0f320acd7d08b0bf596979718d396ceff049bd5968b1de081c5a309a8c08caf06dfffe1ab13c295f8f70becead7cf18cf80ef9b10ed94aec71dcfaac69315f9ffa4eb01c2bdebf72093d591b30bdc93d8bf0486e8b79710e8fecee31dc6ff86cb098fbdcdd701ba92acaf0e9ca8c3fb0bd3e898f718b5feb0c310e0d38f9b1dc2e9a6e713a788caad20899ee1f918b3f3c0d103fcb287dd01b3f1dcd90e9687f4a506c0dcd2fd13a2f2eac92080f3a2b10bc9b1e9bd03f486c89510d69cdfe10e8ddcb4dd1aeff2cca9139ac7ab811ffcddc2cd15e0fce69301a9bbad9f1aede7dcb706b6a6a3c303ede5f8bf10cffc908b08fad0eee315dce786af0bc186a9f518a39cc1c110cdf1a0991db087b7e51394a6dbab1ff6bcf2f715dadc96bd4f04e0df30db0391000812b40168e6bbd94be8d9e501a9bec9c70306dbe830a30303008923bfa0b70106be9f2fca0303008919d7b4c50106b0912fb80303008933000501010311a5ebf6890397d297c50be1ddf4bd22ba83aff959c1f1a517b1e7ace11ffbf389d911edd9ab9504a7ad81dd1affd2bd9923c9de9a9115bbc4bbcd18c1c296f90ab3a8b8b512fdb495ad04ef9ab6e9109bad94c7028d93b6830ad79f92fb21afc4ceb724b5c2a9e316a7a8cb9f1ef1b4a89710e39ac9d3039ceea09b19f593dbd722bf9fb8cf14b185da8b17b783b5b709a8e9d6f311f2f5b3eb03e4dbd5a70e86afd1c324ded58cff08c2a1cff71f9ac78bb322a0c4e6df1492ab889b1cdcb6e5930ece9d86cf0187f0dd9717e09698d320aaa1f5cb129c88978715a285f2b30793ec93ef0fddf7f0e701cfde92a30cfbf0f08123d496abbd07b7e2eeb51e9088a9f1219686859d1387eca6d91bd1f883d10dc3dea58d24e3f195d516d5d7b7911f9fe394891191c9b5c51497c790f10689adb2ad0ed3b98fa5459fb0e10bf1b28ebf22c9d7c9fb06ada48cf31d85c9c8af208bc7a3db11fdadc5971ac7b9a28f0cb99fc3cb17e5b2a1a909d798c2e512a1a49fdd04938ac1990fbf9d9ef701b183c0b30cdd969e914f05debf2ea1039000060b8e0103030be1c4f2950cd2b5e78901cde0a0f102bed195e506f385dea907e3f6d39d09c5d8bd850ab6c9b1f90aef81ecb30bdff2e1a75b9d9b8f01cc8e90830680c2d8c706f1b3cdbb08d395b7a309c486ac970989fbe0ef09faecd5e30bdccebfcb0ccdbfb4bf049bbccd83058cadc1f706ee8fabdf07df80a0d30897b8db8d0988a9d0810aea8bb9e90bdafcaedd03a8f9c7a10499eabc9505fbcca5fd06ecbd9af107a4f5d5ab0895e6ca9f09f7c8b4870ae8b9a8fb0ba0f1e3b50c91e2d8a90cca9b92e32705a2ee2da401ca000504df0195c1d78f05adc3c9cb0bddc7aec301f5c5829f04edca9feb0885cc92a701b5cbd8bf04cdcdcafb0cd9d0d3c902f1cea7a509a1d28c9d0cb9d3fed902b1d4fdc505c9d6f0810bf9dad4f90291d8a8d507e1e68efd0af9e881b904a9e7c7d107c1e9ba8d0ab9eed7d951ecabb50781f090ad0a99f282e905a5f0ecd708bdf2df9301edf2a5ab0585f497e707fdf9b5b30b95fba7ef04c5faee8707ddfce0c302e9fbcab10681fdbced0cb281a1e502c9fef5c10ad681fe8f6dffd1eb08fa82dab927058b882cf701c6000507f3018c87c5a323a2c9e8971482cdffbf0cb2d08b930e899adcd706b99ce8ab1effe196f317afe3a2c72483c18bbf1cb3c397930d93c7aebb05c3c9ba8f079a948bd327b0d6aec71890dac5ef10c0dcd1c30cd8ddd7ad0588dfe3811dcfa491c915ffa69d9d17d5f0eee11085f2fab565f791dd20fcb9b4d105e9d786a9268099a99d16e09dc0c50f909fcc9910e6ea9ddd0996eca9b121ddb0d7f91a8db2e3cd1ff289fbc118a28c87950982909ebd01b292aa910388dcfbd5239f9f9ec913ffa3b5f10cafa5c1c5198383aabd11b385b691029389cdb922a9cbf0ad248096c1f11cb098cdc50d909ce4ed05c09ef0c101d89ff6ab21eee2999f12cee6b0c70afee8bc9b0cd5b38ddf0585b599b31dcbf9c7fb15fbfbd3cf22cfd9bcc71affdbc89b0bdfdfdfc3048fe1eb9705e6acbcdb25fceedfcf16dcf2f6f70f8cf582cb0ba4f688b503d4f894891c9bbcc2d114cbbecea516a2899fe90ed28babbd2798cfda851fc8d1e5d91be0d2ebc31490d4f79704f0d98ebf25879bb1b3219f9cb79d19cf9ec2f115e79fc8db4f04f7ca2cbd0302008902dbfecddb05c5c9cac70b98dfc49f4f8cc4eb01abe5b8e70495b0b5d309e8c6afab0cd291ac9707ada7ecbd0a96f2e9a902b6eae6e105a0b5e3cd05fd8ed7c908e6d9d4b50186d1d1ed03f09cced9039cdcade10686a7aacd0bd9bda4a5018feaa4f101ecc398ed04d68e95d90aa9a48fb10d92ef8c9d07ee85ccc30ad7d0c9af02f7c8c6e705e193c3d306bdecb7cf09a7b7b4bb01c7afb1f304b0faaedf0cbfaeeba501f5dbebf107c8f1e5c90ab2bce2b5058dd3a2db07f79e9fc702d2b4dfed2704e5862ca103020089179abbccff22d0f8fce310bde6accb1bf4a3dcaf0384bbebe30ebaf99bc725a7f3fb8f07dea3fb9303d8c9d98b0f8f8788ef25fc81e8b708b2b1e8bb18c2d7a7cf23f994d7b311e682879b1d9cbfb6ff22f7de8ef105ae8e8ef51c9b88eebd27d1c69ea10ee1deadd51a989bddb90885898da113bbc6bd850fb5ec9afd1aeca9cae108d996fac9148fd4aaad249ff9e9c106d6a9e9c51dc3a4c98d28f9e1f8f111b295e2f51ce8d392d90ad5c0c2c1168bfdf2a5269ca3b1b908d2d3b1bd1fbfce918501f5fe918926f0b19ee109a6e19ee52093dbfead02ca8bfeb112dab1bdc51e90eeeda90bfddc9d9117b499ccf51d8fb8a4e728c5f5d4cb16b2e384b321e9a0b49708f9b8c3cb14aff5f3af029ce3a3970dd3a0d2fb09cdc6b0f3158483e0d702f0f190bf0ea7aec0a31eb7d3ffb76e83ffbb17dafedf832391bc8ee728ecdae6d90ba38ae6dd229085c6a504c6b5c6a914d6db85bd208d98b5a10dfa85e58919b0c394ed1f8be1ecdf01c291ece318af8cccab23e5c9fc8f40dba4a10bf798d48511d2b7abf74f04cadb2be907ee000603960118d483fe9b0ebdd7cfcf24aad9bad71a94ad8c8b11bea9ebaf07a7fdbce31d94ffa7eb12fed2f99f0392f5c5d72396a3dfab0ee9cb829304d39ed3c72696f5fb8b1c80c9ccbf07d3f0efa727d79f88fb22cc88f1d518b5dcc389048983e5f1248cb1ffc51bb6aedee911a082b09d278d849ba51cf6d7ecd90d8afab99102f4ce8ac518e1cff5cd0ecba3c78105f5a0a6a525f8cebff911cbf5e2e107b5c9b4950ca2b890a9028c8be1dd17f98dcce50de2e19e99058cddfdbd25908c979110e3b3b9f906cd878bad20fb84a08516e4d7f1b902b7ff94a122bbadadf519e5aa8d990fcefddecd25bbffc9d51ba5d39b89169abd83e30c8490d59721f192c09f17dae691d30f84e2f0f704eeb6c2ab1adbb8adb310c58bfee759aecb9f20dcdce4f30cb08487db0299d7d98f23ddaf80d319c782d287059aa9f4ef259dd88ec32092c1f79d15fc95c8d101cfbcebb921d2eb858d18fce7e4b10ee6bbb5e524d3bda0ed1abd90f2a115b1fadafb0b9bceacaf2188d097b716f2a3e8eb11e78dd1c507d0e1a2f902c5cb8bd34f04aa8f2b9803020089030330f1dbd704b7d1fdc704f0dee6c902ddf09f9902ceb1e8e101bd9ba9ed74d08ab302f8809bab02afb4fbf16591d3fb04b2e58ce90b0490f82acb0302008903d400510101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_52Block72 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block69 (.cons rankNinePacked7V6component_52Block68 (.nil)))
      35 644 0x60601000000000400050901b6842bd50400050901cee125f80082030301fda41ea0008206d8fac1bebb02e2afc9a08702d59c9cab9f06bed3e7d4eb02ade295cce7069799e0f6b3068a86b481cb0293bbbbe3971895ffd3fd0481cdcafdc903f4ba9e88e107ddf1e9b2ad03cd8097aaa907b6b7e2d3f507a9a4b5df8d03b2d9bdc0d902d6d2838f8106c089ceb8cd06b2f6a1c3e502bcaba9a5b1068bbc9ae5ad0294f1a2c6f90287ddf5d29105f195c0fbdd03f5f084ecc307dfa7d0968f07d294a3a1a703dbc9ab82f307aada9cc2ef03b48fa4a4bb03a6fbf7afd30790b3c2d99f05958e86ca85019ec38eabd10191afe1b6e904fae7ace0b502ffc1f0d19b06e8f9bbfae704edd3ffebcd270293803de401fe000601f00147ef9be38f02c7c5aad8ab06c6f1c8c2e32b82b8e3ff028debe4da8b048dc1f3cfa7088cee91b9df01f0ff81dafb02f0ea8995c904f0c0988ae554a797a19d02d3fda696b904b6e6d28cc506b6bce181e1029aa3e098990499f9ef8db507c2dfe3fabd01a6f0d49bd905a69cf2869107a5f380fbad6d978e9db902eced9d92d506ec99bafd8d50aaab9ea901d095b2d8f703cfebc1ce9307cf97dfb8cb01b3a8cfd9e7039691fbcff30595e88ac58f79cf89dbc702f9a598d0e303f990a08bb105f8e6af80cd01dccdae978503dca3bd8ca104dc8ec4c6ef06dbe4d3bc8b07dbcfdaf6d9270386a13c80030201ec00166b01018aa08de3269caaf73de7b7f5030485a039cc1300052601065201093a013efcc9e75daefcfb1f8fd4a90304bfd138920303008916000c220126ca98930104fe8e360900062f0105120105010008280182030307000303030307003bb99bdb07d18f3ba9f9bd0305b1df34af030300892000450101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block73 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨47,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block72 (.cons rankNinePacked7V6component_52Block71 (.nil)))
      35 225 0x1f0ff9dd18b08baf0fdd19b0e9bc4c1d1a914e5b6a1d1b91ed4a0f1d1d102e8faff9b8906f7928b9b930a9c8afb9b9b0eaaa2879ba510e5fcdb9bab11cf9af79bad0b0cbe02b801b3030200890303055000050401030306030005010105090190b8339c0082030301fc831bfa00820f00050a010a0e0107040108260135f0e0ad0103be8c37a40a0006100131afc39b0103d8c736d30a000b4a0109440118aca8e8f512b0a2dba90fb29fd4c3030485e635a01500062101081f016cfcf8fb01b0c4c0f777b7b5ad03048ff434d703030089000003030303071e00420101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block74 (hcut02 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩],49,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut02 (.cons rankNinePacked7V6component_52Block39 (.cons rankNinePacked7V6component_52Block38 (.nil))))
      31 49 0x203000300050401082e0106040106060102030000020300070009080103030200060601020303030505003a0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block75 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨41,2,true⟩],55,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 3211 0x492b9a1e706d9bcc39307fcfe93e90305afeb12fc0516000508f70107fb9dddf104d2accca107a5a3c1c30304bbcb11e705bf030319000616b301060005c0eab0e70686d6a5c702829ce1ed030395890fe7059c0303008906d3d7fc8507e392e9e908aaf0a0db0302dac10efe059634000508bd01adda88f18d26caf7f0b904fae3b1889101f3d4a087bd02e3dad3e9d9058de6f0b5c504b0e3fc80dd01a9d4eb808901cfdbe9daf103f9e886a6dd039ce591f1f515d680f1a10185dcb4d3bd03afe8d19fa902d2e5dceac104fcf1f9b6ad03b9aab0f683329b9ff5af0586b3d98d8701ffa4c88cb302efaafbeecf0599b798babb04bcb4a485d301b5a59384ff01dbac91dfe70485b8aeabd303a8b5b9f6eb21a6a8f6970191acdcd8b303bbb8f9a49f02deb684efb70588c2a1bba303d0cb80ffef49bbefff9b059dd4a996f30296c598969f0386cbcbf8bb05b0d7e8c4a704d3d4f48fbf01ccc5e38eeb01f2cce1e9d3049cd8feb5bf03bfd68a80d738c6f9808301a8cdace29f03d2d9c9ae8b02f5d6d4f9a3059fe2f1c58f03dc9ba984e5029f000515cd0105a9a4d19be902a295c09b9503929bf3fdb10b8ce2fcdd04dfa59c94b501d8968b93e101fe9d89eec904a8a9a6bab503cba6b285cd4497a184f901b49dd4e79503dea9f1b3810381a6fcfe9905abb399ca8503e7ebd189db60dcc0898703d9cbd49f02ade5e8a08b039dec9c82a716dd8b81d304eaf5c499ab01e3e6b398d7209eead8ad02caab87a49901eda892efb10497b4afbb9d02d3ece6faf304fdf983c6df03bab1bb86b54f40e609c9058501af00067a0101d9d0f9df01fae78f8706b2e1d7e50301e7bc0d9f04fa0303008901cafafa9505cd8fc4b907ce99e9cb0301be9c0ca004ec0303008916f8e3e3bb0cbaa5dcab03a3cfb68d71b3c2f99561d5e5eebd54c7d8a5c94e80d1c18f48e1b2bdc7429aabd98d3ea2f4b6b73cfb8cd5c50b66e30aa004da03020089000004dcd497e50896e7f59505ccc2a5e3030195800b9404d20191000503b10185efbda50580bdfa8904f5daf3d104f0a9b0b504d5b1e0a904d0809d8d04c59d96d504bfebd3b903f4b6a6b103ef84e39503e4a1dcdd03def099c103c3f8c9b503bec7869903b3e3ffe103aeb2bcc503abd9daf703a6a897db039bc591a3039693ce8702fb9bfdfb02f5eabadf02eb87b4a702e5d5f18b029aa0c4830294ef80e7028a8bfaaf0284dab79301e9e2e78701e4b1a3eb01d9ce9db301d49cda9708c68d92af08c0dbcf9308b5f8c8db08b0c785bf0895cfb5b308909df2970885baebdf088089a8c307b4d3fbbb07afa2b89f07a4bfb1e7079f8deecb0784969ebf06fee4dba306f481d4eb06eed091cf06ebf7b08106e6c5ece506dbe2e6ad06d6b1a39106bbb9d38506b6888fe906aba589b106a5f3c69505dabe998d05d58cd5f105caa9cfb905c4f88c9d05aa80bc9105a4cef8f50599ebf2bd0594baafa10591e1cdd3058cb08ab70581cd83ff04fc9bc0e304e1a3f0d704dbf2adbb04d18fa78304cbdde3e704c985829904c3d3befd04b8f0b8c504b3bef5a904b0e693db04abb4d0bf04a8dbeef14f018a880aeb04ce0302008908a9b8a38b0683d7e9af04f0e7ccc1037dec0ac504c70303008905fffbd1c4f104d7f282c9a50483ed9b8bbf036a840aa004c30303008903030592848191fd05c890d784e906b4aa82eac106eab6d8ddad2a978a87c960a3dffab501ccbd8be08d0282c9e1d2f907f7fb949ae108ae87ea8dcd4bc299dfa50181ceefd29103908e9d90ad03c69af3839904b2b49ee8f104e8c0f4dbdd0583c79fd59305b9d3f5c7ff06a5eda1add706dbf9f7a0c31bdaa8cadf51e6febdcb01be80aaa3a301f48d80968f07e9beb2ddf7089fcb88d0e33d85b8a2bb73928e95a70381d1bbd3c303b7de91c6af04a3f7bdac8704da84939ef304e6cddcdbbf059cdab2ceab0688f3deb48306bf80b4a6ef08cdbfe1e58b34edbbc3f701a186e7a9cf01d793bd9cbb07ccc4efe4a30882d1c5d78f208bf5a8e75698cb9bd302e4d7f8d9ef039ae4ceccdb0486fdfab2b304bd8ad0a59f04d890fb9ed5058e9dd191c105fab6fcf79906b0c3d2ea8508bf8380a8a126b0da878d0192ca85ece501c8d6dbdfd107be888ea7b907f494e49aa511cf93ebfd47dbe9dee902d69b979d85038ca7ed8ff103f8c198f5c904aecdeee8b504c9d499e1eb04ffe0efd4d705ebfa9bbaaf06a286f1ad9b08b0c69eebb717f3f8caa301848da4affb01ba99faa2e701d5a0a59c9d028bacfb8f8902f7c6a6f4e103add2fce7cd03c8d9a7e18303fee5fdd3ef0499eca8cda54f48e208e904a6030200895ec7b5ffed3beef4daa102f1c6c4e5f902ceee83c0ad01a1b3bd84b17edafbdee539a9f993cd16d1b7ee8105a5979b9b02ddd5a8ccbf0298a4a681a701f5cbe4dbdb48919e9fdf25b8dcfa9302db90ad85eb02b8b7ebe09f01cde9aca8e701ab90eb839b65dfe8b8834387a792b70290d5b3adab01edfcf287df01a8cbefbcc70185f3ae96fb74c78dc49551eecc9ec90cbdc9d3b102e4eddb84d501b7b394c8d90194dad3a38d4fa9d0d7f52cd18fb2a91ba4eedfc302f3d58090e702aea3fdc5cf028bcbbca08301fa9f9bcd9d01d7c6daa7d101c69ab9d4eb2742be08bf04a10987000502b00183d5d0ab8f01aa97d8dfdb01f79be9c8f3029dddf1fdbf52828bb5a378c493e9ef01c5c8a4d38701ec8aad87d301ffabb1a1f902a5edb9d6c502f2f1cabfdd0d8dc2a59101cdd7ecac8d01f499f4e0d902c19e85c9f102e7e08dfebd6ab0e2c0b50190f2eaf58101ddf6fbde990284b98492e538dd9dcac95f9fa5ff9501aca3b6e8ad01d2e5bf9cf901e686c3b79f028cc8cbebeb02d9ccdcd58303808ee589cf01b4b2fec1b301daf586f5ff02a7f997df9702cebba093e302e1dca4ae8903889eace2d548fcacfcd56fbeb5b1a10182dfb9cbc701a9a1c2809301bcc2c69ab9273aba089f0499030200893bc2d3a6f941cbb686e91be9b1cdf721f294ade72affa8bdcf0188ddd9cf830ba686e4cd0eaab894c53d99d0dd9f14b39af4b5409e828d970b358407f4049602ab000507bc01c8a3cbff9302e3a1e3bfdf01eabd86818f0385bb9dc1db02aeeffa85871b8d8585eb02d189b487833da6bf87e7018ae5cae88d02a5e3e2a8d901acff84ea8902c7fd9caad501f1b1f8ee81038cb090aecd0293cbb2effd03aec9cab0c90fe9c8ba8101aae7dffacd328382bbfd01cd8199fcc976b5f6bff50291b48e80c10198cfb0c1f102b3cdc882bd03818cd3e2e36da9dee3c703a3a68de4df018fc398e5c338f7f5a8ef01d3f68ce9bb5b91afaaeb01f68fc6ebb702c3ced2cbdd2febddccc102e5e88ccdd9528597cebd019fc4a3aee302bac2baefaf038881c6cfd5272efa07cb048a01e6000603e10102e484f781ef0791a7ba9b8b059ad3a3aceb09c7f5e6c6870a87effc82e303e3f9a1fba701eda58b8d87069ac7cea6a303ad93cbc39b07dab68edcb705e3e1f7ee970a9184bb87b30ad0fed0c48f04ad87f6bcd302b6b3dfceb306e3d6a2e7cf03d1daf5e3f107fefdb8fd8d0688a9a28eed0ab5cbe5a88924acddc48d04d1cfa0dda902dafb89ef8907889dcd88a5049ae9caa59d08c88c8dbeb906d1b7f6d0992dc19cc8dd6dbbb285b9059addf59ed503a489deb0b507d1aca1c9d105ad86f3a7f509daa9b6c19107e3d59fd2f101bfdec5cbb501ffd8db889106acfb9ea1ad04b6a787b38d08e3c9cacca905f695c7e9a10aa3b88b82bd08ace3f4949d0288ed9a8ce102c8e7afc9bd06f689f2e2d904ffb5dbf4b909acd89f8dd5069adcf289f70ac7ffb5a39308d1ab9eb4f302adb4c4adb702edaed9ea93079ad19d83af05a3fd86958f09d19fc9aeab06e3ebc6cba33ff4ecc3e7099ab9f2f69f02f6c398eee303b6bdaeabbf07e3dff1c4db05ed8bdad6bb0a9aae9defd70788b2f0ebf964bc96e4bd09bf819d96f5039b8ac38fb903db84d8cc950888a79be5b10691d384f7910abef5c890ad07acfa9b8ccf018983c1859309e3c8c7b7cb03bfd1edb08f2dd6c0acb104daf983c5cd01c8fdd6c1ef4f26e7078e0481030200890303030302b684eb8b9303a3a983aae7018a9aafc98701f7bec7e8db02a69cbce5f70393c0d585cb7ab281a3eb01e7d699c3bf24bce3c2e50191e0fbe2b902eca9aca1e103d9cdc4c1b514d4b59dc90181f8cdbd9d02dcc0fdfcc503c9e5969c9903e8dadcf49962a7f0f2e502bcf0a1b28d03aa94b9d1e103d8f2aecefd52bfc2cdc902ad87f38cf1039aac8bacc501d792d5abeb02c4b6edcbbf2ba899e9df0198ccb289b301c7aaa786cf02b4cebfa6a31bbfebc4c30188e483e49703b9a1d284c532eee68391028db796c2b902fadbaee28d01b7c1f8e1b302a4e691818761ccdb80ad271dcb06bb03f003020089018d8fbef8cd558c988491018f9dfaa3bb031ae606a903eb02fd0303008905ed00530101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block76 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨17,4,true⟩,⟨19,1,false⟩],49,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 1119 0x3031da8e3cda94097c2bf8521eea3e3bb2dbdee89af0f94cfade5050886028e01a9018303020089019ca6f29bcf01c3809a88bb01c9b9e0dacd01d286bef2e501d6acedfef101d8c085c4f701dce6b4d18301def9cc97890806c001f601a201820302008902030268000d07f8010197efff9edb07cac9a5c2bb01d18bd8ffb50883e4ffa3953fe799f0e28d02c3c38cc0e940a0b5cac2e715a2b3a5cbaf52ffa5e3cdad1bd58ccbef8f2881a3bed5f50b01b66e5a51480006079e01050004af9ab3d0e9099fb9ccb3ad04ffdebea7d509effdd78a9906a0e6d3d5ad0b9185ecb7f106f1aadeac990be1c9f78edd19c083ef9f0589df9cd1e36a848ec68b05daa3a7a8cf028b8ca3f3e306fbabbcd6a702dbd0aecacf07cbefc7ad9305eea4e3fceb0adec3fcdfaf06bee8eed3d70baf8887b69b07dff18481af0cd0909ce3f308b0b58ed89b0da0d4a7badf01d8cab49ba106c8e9ccfde502a98ebef28d0799add7d4d103ca96d49fe508bab5ed82a9049adadef6d1098af9f7d9950bc389c48ab702b38f9d9c9b0c93cdcee1a30383d3a7f38705bbe2f4a4a90aac828d86ed0ce491d9b88f2716fd04b602c403020089000068f6b0ed61e9d1b95ea3a1df032f8b059702ba028a000601920113b4a29dd301229404da02b201d50303008912000a04fc015fb5d2a343a9a68b0191e399f1032dc5058c02b70303008951df8dbbc1169dcdc5dd25a3f2b0870326d004f002b101d403030089000000000303030343a8b6fdcd4ad7f7f2a918f2d2d0e30316d203fb029501ca030300895fc4e0bfc307f4a5e9af4fdc94ece503118503cc028a01c67000061701030302f4ead18dad0108f702dd01e801bc03030089030304d2eb9aa0b516e6dcc593c10c91fa9887d906e7c981c1e503d1f5d29da115e5e6fd90ad0b9184d084c505e6d3b9bed101d08ac296f913e3fbed8a85098f99bffe9d03e4e8a9b8a94f94fa93e512e386a586f1088ea3f7fb8902e3f2e1b5950bedebb6eedb06c3baa0a8e713acfab4d5ff0e82c99e908b0aecf5eeebc705c2c4d8a5d312ac84ecd2eb0d81d3d68cf708eb8adee59f03c0d9c89fab10aa99dcccc30affe8c686cf07ea9596e28b02bfe4809c970fa9a494c9af09fef2fe83bb02e5c9aed2a714f9bad9c5b30aa4d8acb9cb04faa795f3d701e4d3e6cf9313f8c591c29f09a3e2e4b6b703f9b1cdf0c317a18b9881eb11f6da81bbf707a1f7d4b08f01f7c6bdea9b16a095cffed710f5e4b9b8e306a1828cacfb76d0f5e7870a80c9cba0cd04d698b4dad911bfd8c987f10c95a7b2c1fd08ffd4839db903d5a2ecd7c510bee38184dd0b94b1eabee906fde8f3979101d3b7dcd19d0ebcf7f0feb50992c6dab8c105fcf3ab93fd52c294ce890dbc82a8fba10891d192b5ad119bc9e7eef30bf198d1a8ff019cb6a49d9713b0a7cf90a3109ad49febdf0af0a389a5eb1bc0dc9a8312afb2878d8f03fb889b8dd5168ef9c680e10bba9798f4f9068fe682af850f99ded7e8cb09efadc1a2d712f9a696dc9d4f078d02c001df01ba03020089030303fc002f0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block77 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨17,4,false⟩,⟨19,1,false⟩],41,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block76 (.nil))
      27 2716 0x3ef9abd895e31dffb3fbc8c71dadc09fd5ff3dd5c4a0b0d31bb7e58bfea73bdfe98cd8fb3b8df5b0e6b31a93fdd4999715d6d3d0f79f35fed7d1d1f335ace3f5dfab14b2ec99928f33b788e287d312bd9185bab711eb9da9c7ef3293a1aaa2c30185a7cda7fd21adabce82d120dbb7f290894183bbf2eadd1ee5dcdeb8b13f8de0df93853ebbed83a0bd1dc1f5a6d3a11984cba3b1a939accfa48bfd38dadbc899b517e0e3ebcc9936e580b4c1dd15eb88d7f4c1159994fc81f935c198fcdccd07e196f29c9128899af2f6e527b7a797849d06bdafbab78125c1cc83acc504c7d4a6dfa903f5e0caece1249de4cbc7b51fe0bac8a5bd4088bec980913fb6caed8dc91ebcd390c0ad3dc0efd9b5f11cc6f7fce8d51bf584a0f68d3c9d88a1d0e10b8f8ec4d69b2bb792c5b0ef2ae59ee9bea709eba78cf18b28efc3d5e6cf07f5cbf999b307a3d89da6eb27cbdc9e81bf238eb29adfc70294babe92ab01c2c6e29fe321eacae2fab740eee7abeffb1ff4efcfa2df1fa2fbf3b0973fcafff48aeb0ebd869790a52ee58a97eaf92e9396bbf8b10d999edfab952c9dbba8a0d90ba3c3cbd3bd0ad1cfefe0f52af9d3f0bbc93b8dd5f0e8f31a93de949bd719c1eab8a98f39e9eeb983e308dbf4dc899d2983f8dce3f13997fadd919b4f61473e38350302008919e7f2938cfd19bd81e3b1b118e7a183fa9918bcb0d49ecd16e5fee5d4d116bb8eb5f98515e5add6c1ed15babda6e6a110e2988ae3f910b7a7db88ad0fe1c6fbd1950fb6d6cbf5c90de0a4ddabcd0db5b4add0810cdfd3ce98e90cb4e39ebd9d0c9fab86cfb70bf4bad6f3eb0b9ed9f7bcd30af3e9c7e187099db7d9978b08f2c7a9bbbf089ce6ca84a707f1f69aa8db0399d0fea6b302eee0cecae70298ffef93cf01ee8fbfb88317ddd0ee8730bec9faea992fe8e99bb3812fbdf8ebd7b521dff9c7ac8921b58997d0bd20dfa8b899a520b4b888bdd91ede8699f3dd1eb395ea98911dddb58ae0f91db2c4db85ad18da9fbf838518afaf8fa7b917d9ceaff0a117aede8094d515d8ac91cad915adbbe1ef8d14d7db82b7f514acead2dca91497b2baeec313ecc28b92f71396e1abdbdf12ebf0fc80931195bf8db69710eacedddacb1094edfea3b30fe9fdcec7e70b91d8b2c5bf0ae6e882e9f30a9187a3b2db09e696f3d78f088fe5858d9307e4f4d5b1c7078f93f5faaf06e4a3c69ee306ceebaeb0fd06a3fafed5b105ce9a9f9e9905a3a9efc2cd03ccf880f8d103a287d19d8502cca6f1e5ed02a1b6c28aa1028bfeaa9cbb01e18dfac0ef018bad9b89d760bcebae8b4b84d3c0a52094a3e4d90adc8bf6f34f05ad01be775c07c000060dce0105000000248fc5ef29f4b3870189a6f3c50375cf07be02fa0303008926dc89997aa7c68d01a48da4c7035d8506fd02ed30000507de0183bbe0cb6d99d3cf6288cd91034da806c602e913000a07910101afbe9ac965d1c589019d9ba49b0336e505e802d7030300892a8ef9e8d12aa4f2b2e52ad0e3c78d2ae6dc91a12bd4b784852beaafce992c96a0e2c12cac99acd52edfb1baed2ef5aa85812fa19b99a92fb793e3bd30a4eed6a130bae7a0b530e6d8b4dd30fcd0fef166c4d2ffef66dacbca836786bcdeab679cb5a8bf688a909ba368a088e5b768cbf9f9df68e1f2c3f31aff9aa330f7e4b75ce8f8df72e1c2f301e0bcb5d701f6b4ffeb02a2a6949302b89edea709bbeebedb09d1e788ef09fdd89d970a93d0e7ab0b81abda8f0b97a4a4a30bc395b8cb0bd98e82df0e8ca690f70ea29edb8b0ece8fefb30ee488b9c70fd1e3acab0fe7dbf6bf1093cd8ae710a9c5d4fb45f1c7d5f94687c0a08d46b3b1b4b546c9a9fec947b784f1ad47ccfdbbc147f8eecfe9488ee799fd4ac1ffa8954ad7f7f2a94b83e986d14b99e1d0e54c87bcc3c94c9db58ddd4cc9a6a2854cdf9eec9917ad95b5af17c38dffc317eeff93eb1884f7ddff18f2d2d0e31988cb9af719b4bcaf9f19cab4f9b34f92b6fab14fa8afc4c54fd4a0d8ed4fea99a3811ab88fec971ace88b6ab50968ab7a94f2eef05c102d4030200891db3e49ab715fec7bcfb07948e828373aefdd3874ea4edffdb46efd1a29f388597e7a730cffb89eb3cb6f59be33581d8bea726979f83af1ee282a5f36da7ff818765f2e2a3cb5788a8e8d34fd38c8b974bf8bddcb944c3a0fefd35d8e7c4852ea3cae6c90999bb939d01e49eb5e166c9f1a9a95f94d4cbed6afbcedde563c6b280a954dbf8c5b14da6dbe7f5289ccc94c920e7afb78d11fcf5fc950ac7d99ed935b1e4b1fd2dfcc7d4c11f928e99c917dcf1bc8d66a2ee97a15eedd1b9e5508397feed48cdfba1b154b4f5b3a94cffd8d5ed3e959f9af536e082bdb911d5f2ea8d0aa0d68cd16f86a9809967d18ca2dd63f6bdf3ff5cc1a196c34dd6e7dbcb46a1cafe8f2197bbaae319e29ecda70af7e592af03c2c8b4f30fa9c2c6eb07f4a5e9af6cd9f8dcf765a4dbffbb409accac8f38e5afced329faf693db22c5d9b69f1eeb8b87c117b5eeaa8508cbb4ef8d01969891d14fdc94ece548a6f88fa939bcbed4b13287a1f6f52eacd3c89726f7b6eadb188cfdafe310d7e0d2a70cfd92a3c905c7f5c68d01eda797af4f26b9059502cb0302008913a5b8b2a711ad9991f330978cf4f1031fa704ef02c501e706d9002006b60102c6a5f8c9010faf02da01c0018b030310000605ef0106002ba5f8f52cfdffe5018aaa8d8f03559006d60215000505ea011ddfb8f35c84b3931ed6e6b10346de06a102de0303008901b2f9b4e1678fbe81019ddaccc3033b8e05e702d3030300892eb3afc1019883ebd170abffe703329005c702cd030300893b81d3d7ad48e9b38fa164b8f1ff8907a6c5ff954cada396d95a9582cecd0aeab686cd18d295bec1048ab6ddc911f29695bd2dc1d585a53ba9b4bd9915b6869cf5239de5d4e93eeda4c4d14cd583fcc51e8bedfccb2bf3cdb4bf47c38ca4a755aaebdc9b2fb7bdbbf73d9f9cf3eb58eedbe3d366d6bb9bc7528edcbacf5ff6bbf2c310cbefaac31eb3cee2b763baabf9fb06a7fffa8721f7bee9ef2fdf9ea1e34f9aadfeef5d828db6e30dd7c0eee31bbfa0a6d760c5fdbe9b03b3d1bea71f8390ae8f2ceaefe68318a391858b268af0bcff41daaface74fc28ee4db29cee0c4b737b6bffcab5385feec9360eddea48732a4c8a48d408ca7dc815bdbe6cbe969c3c683dd43d097e3b951b7f79bad028daad3ad0ff58a8ba166a7b6e29109958ae29d24e4c9d28532cca989f90cd8fae9d51ac0daa1c936909991b143f7f8c9a515aee2c9ab2396c2819f3ee680f1874ccde0a8fb26dab288d734c291c0cb5091d0b0b35df9afe8a72fb099e8ad3d97f9a0a158e7b8908966cf97c7fd388681c88345ede0fff717a4cafffd4f2af105a202ca0302008909bae8c3b7a70c9cb3acf3a303a5c7ba839b068792a3bf9705b586ed83830896d1d6beff0dd9e7a9b6f70281b0cd8af30acf96e4dcf10db0e1ce98ed04b9f5dba8e5079bc0c4e4e106c9b58ea8cd09aafff7e4c9349484f4c10395deeeb0bd0cf7f3a7a885019fbccafc8106e2d29df3f909c49d87aff508f291d0f3e10bd3dcbaafdd02dcf0c7bfd505bebbb0fbd10e8ca1c8cdcf02b3eaeca1cb07f780bf99c30ad8cba8d5bf0a86bff299ab0ce88adbd5a703f19ee8e59f06d2e9d2a19b66cea48b9903c8998dc795098baee0bf8d0becf9c9fb890680de9be58708e2a985a18302f68dd78b8127239604f902c10302008905d100070101034087decf01118b03e802a601e203030089120031010100030303000500
      (by decide) ⟨20, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_52Block78 (hcut01 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨43,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],33,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_52Block77 (.cons hcut01 (.cons (rankNinePacked7V6component_52Block74 hcut02) (.cons rankNinePacked7V6component_52Block73 (.cons rankNinePacked7V6component_52Block75 (.nil))))))
      42 1396 0x48594b0e3afd307ec869bb4c59703d8f7f984c8af07bfe9e3d5ddf30380bf89c6f9e706e7b0f4988fab02d4a2d1e892c306bb94bcb9a8877794bb8e8e8f04de86a5dfa3d34af883afa6eb04b1e9ee80bcaf0bd3b18bc4809303d9b0fec2ede70ba794d3e598ef03ad94c6e486c30b9186b7f5e59d039786aaf4d2f10ae4ea8096fdf902eae9f395ebcd0a8cb190d9afb10292b183d89d8509e094d8fac88d01e694cbf9b5e1088386c2a0c3d90986b59fb1ad07d6ea8ac1dcb50bbddbf592f1f906feb19b848ded0ae5a385d5a3b106d294e3a5a6c90ab986cdf6bc8d01e786d6f680d105cdf8c1c7969501baea9f9799ad05a1dc89e8aef162b1afd9cae504c9a39aaae0a93694f7fae3c1049d86e2cbf9850ab9f8d8f386fd02bff8cbf1f4d10a8ddca1949fd90293dc94938dad09b5a3b1d6d19101bba3a4d5bee5098986f9f7e9ed018f86ecf6d7c108f2f8de88b69b78f8d187a3ef08c6dca6a9cef74cdc99a8bccb07eea3b6ec80af0bd595a1bd95f307c286ff8d998b0ba8f8e9deaecf05e4f8e8b394d709cbead384aa9b05b8dcb0d4adb3099fce9ba5c2f704e0a3c196deeb08c795abe7f4af04b48789b7f7c7089af8f4898d8b049df8edc8c3f50884ead899d9b903f1dcb5e9dcd107d8cea0baf2950399a3c6ac8e89078095b0fda3cd02ed878ecda6e506d3f8f99ebca902d6f8f2ddf39306bdeaddaf88d702aadcbaff8bef0691cea5d0a1b30294ce9f8fd89d05fbc089e0ede101fec083a0a4cb4f01e5674d4204a8000605c4010604bc010301000504b4010ad8aeadcddc830dfdeacaa6c49702f1f4e1cfc9cf0697b0fea8b1e304fbefebdbefd708a1ac88b4d7eb0eeca4c1e6a8933af2bcb6c5b70b99e18a80e1ef0ebf9da6d9ca8303b3a7be82cfbb06d8e3dadbb7cf05bda2c88ef5c308e2dee4e7ddd70fadd79e99adff7ca598e9cba302cf83a795ffad05f4bfc3eee7c10cbfb7fda0b7e90fe4f499f99ffd0ec9b387acddf1188181fcfb9506e2f9bbaecbbd0a88b5d887b3d10390b683c9859906b5f2a0a1edad0d80ead9d3bdd510a6a6f6aca5e90f8ae5e3dfe3dd59b3deb0818107a4ac97e1d1a90ac9e8b4bab9bd04939bbcaf90f107b8d7d987f9850e83d092b9c9ad11a98caf92b1c1108dcb9cc5efb501dc9997968cd908a791d0c7dd810bcccdeda0c59504d4ce98e296dd07fa8ab5bafef10ec582eeeccf9913d0e9bcecbd10cefdf8f8f5a1029dcbf3c992c508e8c4acfae2ed0c8e80c9d3cb810de0ded7ffff8b11869af4d8e79f05faa58c81ecd7099fe1a8dad4eb0884a0968e92df0ba9dcb2e6faf31de6ca9080ab03c3a2e6e8e8bf0ea291b4b384f711c7cdd18bed8b06bbd7e8b4f2c309e194858ddad708c5d2f2c198cb0beb8f8f9a80df5f99a6c386970484d5c39beeab05d7b3d1c8a2b508fcefeea18ac90fc7e8a7d2daf10196b6a2a2f89511d1e3b1df80f903a0b1acaf9e9d09eba9e5e0eec50d90e682b9d6d90ee3c490e68ae332928bb6a88706fd8ac4e7f8af0aa2c6e1c0e0c30bf5a4efed94cd0f9ae18cc5fce110edbf9af2b0eb4f754f423b0302008904aa0005010105040103030500020303030303020302031bf1b19ed933d5a2879d1bea8df6b323e0de999f0bf5ca88b50526bc099c05db2e0006260137a095f8f73891c3c4b325acf3f1fd38ca9aaa9125e5cad7db0521a508f705d6200006019a010203030312e28fb2b534f3a7c1e91b989d83a726c8cfdde30cedc59fa10519e6089505be03020089030327f5c1d2873786c9b68339c9b5b1ad3ecf8da8814191f9a3ab0515f207da05b1030200891ce59893fd02d79d92d109ccb2dbff17b6ddeedb1eabf3b8890514e107c305ad0302008912f987c6cb35eaedc9d720fde0c69947a3e0cb9d32b6d3c7df0502ea02e502e202e0030200890203019a004701010504010303030300060101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
end

theorem rankNinePacked7V6component_52_closed (hcut01 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨43,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],33,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankNinePacked7V6component_52Block78 hcut01 hcut02)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  change (rawFangClosedBelow [(3,6,true),(7,1,false),(17,2,true),(19,1,false),(43,1,false)] 45 4 (10^21) ∧
    rawFangClosedBelow [(3,6,true),(7,1,true),(17,2,true),(19,1,false)] 53 5 (10^21)) → rawFangClosedBelow [(3,6,true),(7,1,false),(17,1,false),(19,1,false)] 33 5 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  exact box_closedBelow_iff_raw.mp (rankNinePacked7V6component_52_closed hcut01 hcut02)
