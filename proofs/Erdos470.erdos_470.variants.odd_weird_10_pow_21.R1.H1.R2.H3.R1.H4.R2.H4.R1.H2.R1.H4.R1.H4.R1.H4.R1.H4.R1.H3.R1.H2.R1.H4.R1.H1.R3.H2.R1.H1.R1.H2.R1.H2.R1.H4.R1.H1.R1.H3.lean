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
  private theorem rankNinePacked7V6component_49Block0 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨97,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 195 0x3a6938e92a305ef968ea1f304fac8acadd5019acac8b9bd05888f88d0f501fab284e0d133c3c2e8bf01d88582f0a71196c0f89504a18882fff701b5d880fffd0b14b1049e02bd030200894b000678010193018800820303070006ce95b0dc9b0682cdd08fcb01d3d797d4c501888fb787f516e3e694fd0791f9b5a59902f5f4f4fda702d09184d6ff068ddbec9f8d0284c9a48aaf05e7f7fbf8e50b53b6099e030200895400050401051c010106008104001016010303060003030600130101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block1 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩],99,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 1366 0x209b8685bebd25f9e9b4cfc907c9dae8aec10da8be97bfcd14d9d8d1e905f3bd87e2f511b183e6858d178fe795969913e3abd3ff8119c28f83908d24ffd5e1b2a570e3e680911dcad4d1d5cd23a9b880e6d904f9a9b4c5d10ad88ce3d6dd22bea990c0f3289d8cbfd1ff09ecfdf3b0f70fcbe1a2c28302b7fce3d49f0896e092e5ab13d4a6f187c319b38aa098cf1686cedf81b71be5b28e92c327a2f8ecb4db039486f182c71fedf7dcd88325ccdb8be98f079cccbfc8870cfbafeed9932784efa6c5df02f5fdab93cb0eb3c489b5e31492a7b8c6ef06fec2f9d98b0cdda6a8ea97189aed878caf1df9d0b69dbb1acd94f586a320abf8a497af01fbe9d7f6a707dacd8787b324b4bdf2dcef25cbf7aadb0be392d5ccf311c1f684ddff29a892b1c8950599a0b6968110d6e794b89916b5cac3c9a509a1e684dbc10f80c9b3eccd1abe90928ee5209cf3c19ff11cf0b88088d922cf9baf99e5049f8ce2f8dd09fdf09289e926d7e0fddfa502c8ef82ad910e86b5e0cfa913e5998fe0b501dde09287ab07bcc3c198b712fa8a9fbacf18d8edcecbdb0bc5898fddf711a3ecbeef831ce1b39d919b22c096cca2a710b8ddcec99d1697c0fddaa921d587dbfcc127b3eb8b8dcd15acb28db4c31b8b95bcc5cf0983dcbeecc54f16e004b302c303de00067501019ee8ecd7a501d7a0c1aa8905f6d0eda3e30311bc049402bd01f3030300891f000a06d201028082a896bd019c94e694cd029bb694a9c301b7c8d2a7d321e4afa4eb02d29deccfcf3d989bb7f10ba1bab6f904d0e0c8f9bb0681f8d88fa9049ee9e7f8c30b1399048e02b703020089030306000303018701820082030307000483a2ca8a8d29ebd798e0b9038981c18d9128f1b68fe3bd0194bfaf939926fcf3fde9c51a9ea6969d2682d2f4ecc934d0d8b3e5b1219fadc7fbdd33d6b7aae8b520a58cbefee131e1f598eebd1eb0caad84e930e7d48ff1c11db6a9a487ed30aac3cbb3831cf998dfc9af2fb0a2c2b6871bfef7d6ccb32dbbe0b0bc8f1a8ab5c4d2bb2cc1bfa7bf93199094bbd5bf27de99facea714acef8ee4d326e3f8f1d1ab13b2ce85e7d724efb6dfd7b311be8bf3eddf23f595d6dab710c3eaeaf0e316c5c6d984ef03949bed9b9b15cba5d087f30299fae49e9f13d6e3be8dfb25b8d2a4a712dcc2b590ff38c4f783e7ab0df99d88a09333e1d1d6f6bf0cfefbffa39732e7b0cdf9c30b8ab9eda99f30f2eebbffcb0a9098e4aca32ff8cdb382cf09d3889fede52fbbbceec49108d8e796f0e92ec19be5c79506e4a584f6f12cccd9d3cd9d05ea83fbf9f52bd2b8cad0a10186decf898926ef939ddfb50cbdc68c8d25f4f294e2b937b1daeed2952480b082e8c136b7b9e5d59923868ef9ebc535faa9a196db22c8feb5ad873580889899df21ceddacb08b338bc6869fe71fda9b9ab6933291a4fda2eb1edffa91b99731d494b8e4ad1ea2e9ccfad930d9f3afe7b11da8c8c3fddd309ce2eba8f31cebb7ffbf9f2fdfd2a6eab54f4ec808fb04b6000601f4010eddeafddded19f9d7d1c10abbf0dbd4e90fccec9dd6bd01f7fc97c2e10788f7d9c4b511aaeeddc7dd02e6fdb7bbb105afbb98bc9b0ac0b6dabdef018dc0f6b397069ebcb8b4eb0c9eb99aaf8f11afb4dcb0e307fcbef8a68b0d8dbabaa7df06a7c8b686f70bb8c3f888cb0285ce93fdf30796c9d5ffc70d96c6b7f9eb12a7c1f9fbbf08f4cc95f0e70e85c7d7f2bb10ce85b8f3a5028a9492e6f90cac8b96eaa111bd86d8ebf503e896d2d89908f99294d9ed139b8998dd9504d797f2d0e9079fd5d3d1d30cb0d195d3a702fddbb1c8cf088ed6f3caa30ad794d4cb8d0fe89096cce112b0cdf7cdcb2748ea08ea0302008900000103008101f8000b01010f1201030305000303060700100101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block2 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩,⟨109,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 2584 0x1cedbcfdb1c0d117f392a187cfed0dfebce8b3eea50984928c89fdc112ed8be2f3e0cd0df2e186c9efe903fe8bcdf68ea121d0b09687b4bd21b8f8d2b3b7c51cbecdf689c6e112c9f8bdb5e5990dcfcde18bf4b517b8c7b7f5d7c112be9cdbcbe6dd08c9c7a2f8859503cf9cc6ce94b101928798b99bff1ee4abe0cac29b14efd6a7f6e0d30ff5abcbccefef19dea5a2b6d2fb14e3fac68ce2970aefa58db980cf05f4fab18f8feb05ddc2edbb92f363989191a28f19bb91fcf8d7c714c0e7a0cee6e31ea9e0f7b8c9ef19afb69b8ed98b0fbae0e2baf7c30ac0b6869186df0ef4ba97bf80db09fa8fbb958ff705ba82c1aeaf1dd7decad2d4cb04f488fd81a0d722c6adc592c6f318d1d88cbee5ab13d7adb094f4c713bff5ecc0f7cf0ec5cb909786eb04d0f5d7c3a5a322a39a9fd4cbbf09bfc4d28397cb04c599f5d9a6e71d9d93e1c0dc9f18a2e98596ebbb15e5d3d781f38910eba8fad882a506f6d3c284a0dd01fca8e5daaff90be5a2bcc4938506eaf7e09aa2a11fc2f1cc81d7d91ac8c6efd7e6f51ab18fac83e9fd15b6e4cfd9f9990bc28f978697d106c7e4badca6ed10b0de91c689f90bb6b3b59c999501c1ddfcc8b7cd1f9482c4d9dde91cd6ed96c4e5b717dcc2ba9af4d30de7ed81c7938b08edc2a59da2a712d6bbfc8785b30ddc919fdd94cf03e7bbe789b38721b9e0af9ad9a31efccb8185e0f11a82a0a4dbf08d108dcaec888ec50b93a08fde9de108d68ae1c9a5af03dbe0859fb4cb019ecad78abc994f13fb04b904ac000603970107002cb7bce4d527dc8d86e11ea5adcaf919c9fded8502818f97c143d99081cd3aa2b0c5e535c780e7f139fb958d99359fe5afa52be985f3bd278dd695c90fc4e7c0850ae9b7e29101b2d8a6a9438ad990b51dc3a8fdbb18e7f99fc70fb199e3df0ad5ea85eb39c0abf8a734e4fc9ab32bae9cdecb26d2ed80d72b8781a5ff26abd1c88b1cf4f28ca31899c2aeaf50d3d8eb42a8d4c2f738f1f5878f3496c5a99b468eb1f78741b382999337fca2ddab33a0f2ffb71bd884a9f316fcd4cbff0dc5f5909708eac5b2a30d9ed9d7cb08c3a9f9d745bffb85ef40e4cba7fb299bdcd2b724c0acf4c31b89cdb8db16ae9ddae7379a9e8fed32beeeb1f929888ef69124acdf989d0ce3f0c2d90888c0e4e5458591f0fd40a9e2938944ddf6b8b14082c6dabd36cbe79ed531f0b7c0e11aa7c8eb9d15cc998da90c95b9d1c107ba89f3cd28a68aa8d323cadacadf1a93fb8ef715b8cbb18344a38da3bf3fc7ddc5cb3690fe89e331b5ceabef0bee9e98f50792eebb81448fbfc7993fb48fe9a519ecdfd6ab1591aff8b735fdb0adbd4f66b70a9e0391000709e0019bf0facf07bab7beb305f7c1f7fb019685eddf01aee1a4d304cda7e8b7038ab2a1ff06a8f8e5e303d4c4c6db06f38b8abf05b095c4874ed9b9eb67b4f0df0485fbb4c302c385ee8b05e1ccb1ef07b0efd3e102cfb3c9c5018cbe838d04ab84c6f104c3dffde507e2a6c1c9069fb0fb9101bdf4f0f506e9c39fed02888795d14591cf9903e3d892fd03fcb3c9f1079afa8dd505d884c79d76c8bd8105daeab88579aeade907b6bbb5b102d4ffab9502eddae289068ca1a5ed04c9abdfb507e7f2a3990593be84913281f9f506ef8f81bd028dd2f7a102a6aeae9505c4f4f1f90481ffabc107a0c5efa56fe6c397048ead86fb02cbb7c0c305e9fe84a70682d9bb9b01a19db0ff07deaab8c702fceeaeab28ba8fa303c780d38702848b8ccf05a2d1d0b305bbad87a759f0fd8b0796fe84d302b5c1fab70484e59ca907a3abe08d05e0b699d57efa8fb90197d5c6ad04b69c8a9102f3a6c3d90691ed87bd07e190a9af02ffd49f9301bcded8db04dba59cbf06aac8beb101c98cb4950398afd6874f0f9a972cd00386000804de01069d9baaf505d3b3a3a904bfe3949103f5fb8cc50184f2e6c93b8adefd17c18fa8c516f7a7a0f916d2b39d931688cb95c714f4fb86af14ab92fee311ba8ad8e710f0a2d19b0fdcd2c2830f92eabab70789b9d08f06bfd1c8c305ac81b9ab04e299b1df01f1918be301a7a9849713d8f4ff17e3c5c69317bed1c2ad16f4e9bae115e199abc91597b1a3fd12a6a8fe8111dcc0f6b510c8f0e79d0fff88dfd10fda94dbeb0f90acd49f0dfcdcc5870db2f4bdbb0d8e80b9d50cc498b2890c9fa4aea3275efa0a8a01c600060585010fa5eebb07c4b083ef06aebf92d705e3c6da8b02ececbf8f02a1f486c3018c8395ab418adcdf27f792b707dd81a7eb06c790b6d305fc97fe870385bde38b02bac5aabf01a4d4b9a759dc80db04b4a18bb503e9a8d2e902d3b7e1d10288bfa9850791e7dc8906c6efa3bd05b0feb2a504e685f9d904ccf2afb10481f9f6e502ec8985cd02a190cd8107aab9808506dfc0c7b905c9cfd6a104fed79dd504fe94f7a904b39cbedd039dabcdc502d2b394f907dbdbc7fd0790e38fb105faf29e9905aff9e5cd0596e69ba504cbede2d903b5fcf1c102eb84b8f507f4acebf907a9b4b3ad0693c3c29505c8cb89c901a38dc6a358958dd707c2a6eabf06f7aeb1f30480d496f703b5dbdeab029feaed9301d4f2b4c701bbdeea9f70e6b1d307daf88ebb078fffd5ef0499a5baf303cead82a702b8bc918f01edc3d8c305c888e39d04fd90aad103e79fb9b9039ca780ed25cce5f107dad6fba506c4e68a8d05f9edd1c101d4b08e9b0189b7d5cf07f3c9b2b707a8d0f9eb038393b6c502b89afdf90692e088d34f0e8c902bf80302038c00060290010dc0d1d3eee70a9ba09ecce303d0bdb488db2b8bfee6d70fc09f9ce8c30c9aede7c6bf05d08afd82b702aad9c7e0b35880ed8fb10d9ad4cc83ad06cff1e1bfa503aac0ac9da102d7ceb6898d0f9aa294fd8908cfbfaab98105aa8df596fd06d6e9c7fcc503b1b892dac10ccedabcacb909a9a9878ab508d6b790f6a105b185dbd49d0ecea885a6950ba8f6d0849109d69df5b38f06b0ecc0918b0fce8ee9e3830ca8ddb4c0ff0bd5ebbeaceb08b0ba898ae701e5d79ec6df0ea8aafdbadb0cd5d2a2e9d909b0a0edc7d502e5be8383cd0fa891e1f7c90dd5b987a6c70ab087d284c308ddaef7b3c12759be09ed03020089030304f7e7aa9705c5d1fcd301ecc5fef1030da4a52afc030300890000000002febce1fde106c19993c9f102dbc7dff8bf069ea491c4cf04d2acbcf2e70295dddbedfb04afb7baedc50690e5d3d3cd01babd93cf9702e3bfe69bdd039bebacb59f0b52a409e402d7000601f2010981c5d691e30bd0b5c8cccf10ee95adc2a702a4ffd2b3930fafaf8ed9af6699b3ca9b0683f998bff308d2e98afadf01ae9e9db39503fd8e8fee81099aedf4e3d90be9dde79ec507dc87d5fae10aaaf7c8b5cd0fc8d7adaba57fc1d29c91039fd4f9bff905eec4ebfae50b8ca4d0f0bd0ddb94c3aba909cdbeb287c50c9caea4c2b12288bbee8902f0f8aea8f50ce4b38eabab0fb3a380e69703b8fd9891ef0687ed8accdb01fa96f9a8f704c986ebe3e309e6e6d0d9bb0cb5d6c394a705918bd5ccdd07dffbc887c90cfddbacfda10fcccb9fb88d08a880b1f0c30af6f0a4abaf03d2a5b6e3e5274bdf09b9030200890001f10005040103030703001c0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block3 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩,⟨103,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 3097 0x68e5e7ada8f301d1f2caa5b7a321c8a2faa9ed018ad585f2b89d02a8a89aa6cde503abd895fcdfe101e18ad5f3cedf0295d187afd5f74b83c7a6c4f502feddeaa7e4a77fc9f8e2cc8d0b1bba04ea0302008952000617b4011fedb2a30dd3ba8f04c6be85030192b50baf1200060fd80105179401a68eb9a707e5efbaab65aeeeb301a58fefb703e3f4f4cb04a3d5f5cf05a397f7d705e2f8f8db04dfc4b993059fa5ba97069ee7bc9f06dec8bda3019daaf4b701dd8bf5bb02dccdf7c3039caef8c707bca0e08907fc81e18d7bc1959501bba2969903fa879bad04b9e89cb105b9aa9eb905f98b9fbd04f5d6dff505b5b7e0f906b4f9e38106f4dae48501b3bd9b9901f39e9c9d02f2e09ea503b2c19fa907e8c5adcd28a3e0d101a7e5e2d901e7c6e3dd04a6abe8f104e68ce9f505e5ceebfd06a5afed8105a1fbadb905e1dcaebd06e19eb0c507a0ffb1c901dfe1e8dd029fc2e9e1039f84ebe903dee5eced07fed7d4af3eb687b301bdf889bb01fdd98abf04bcbe8fd304fc9f90d705fbe192df06bbc293e305b88dd49b05f7eed59f06f7b0d7a707b791d8ab01f5f48fbf02b5d590c303b59792cb03f4f893cf14e7ad9154c8ae9501d48ab09d0293ebb1a104d2d0b6b50592b1b7b90691f3b9c106d1d4bac502f1c3d48703b1a4d58b04b0e6d79304f0c7d8970190b6f1d901d097f2dd05f089da9f4f15ddf531c7038a00080ada0105d6f3d7eda4fb0aebdcb9c4c4af1595adfcf383971aaa96decaa2cb13b79b8af58bcf18cc83ecccab83029acdf3f1b5eb07afb6d5c8d59f0e9ce2b4fba4f713b1cb96d2c4ab1ddb9cda8183930294fdffceeec71bfd89e8838bcb36eb8dd0f6ff0ae0bcd0ffb5e70ff5a5b2d6d59b02929685bdcaf507a6fee794eaa911d0d0aac3a99116e5b98c9ac8c50ff2bdb8c5b1c91587a69a9cd0fd1fb0f7ddcb8fe503ead98398fb990ad884e2cbcaf10fecedc4a2eaa51a96bf87d1a98d1faba7e9a8c8c118b8ac95d3b1c51dcd94f7aad0f9079bdefecfdbe10cb0c7e0a6fb951be3e29ce7cae91dc3c2b5b69d0ac79585e3f5850fdbfde7bb94b908e98293e5fdbd0dfdeaf5bd9cf118a7bcb8ebdbd91dbca59ac2fb8d03cec9bdec96e508e3b29fc3b699138d83e2f1f58118a1ecc4c994b511aef0f0f3fdb916c3d9d2cb9ced12a3d9f0a7d505a78cbbc7c789189f84cab7f0e31db3edac8f90970782b7b3b49aff0c97a0958bbab305a4a4c1b6a3b70ab98da38dc2eb14e2dee6bc81d319f7c7c893a18709ebebbcbcdf059ed4cd93dc930fc8a690c29afb14dd8ef299baaf0dea939ec4a3b312fefc809bc2e71da8cdc3ca81cf01e2aee997ed8314daa6f88896dd19ef8fd9dfb69103bdd9e184c0f908d2c2c2dbe0ad01dfc6ef86c9b106f4afd0dde8e5119e81948ca7cd16b2e9f5e3c78108cfdac8cabcdb0de4c3aaa1dc8f188e94edd09af71da2fdcfa7baab0fbfeea28eb08514d4d783e5cfb906f1c7d6ccc5934f159004ca04aa000603970107002cbea3dba70789cbeaab41aff5c8b31bfb9dd7b728cbacc2cb0396d4d1cf3dbcfeafd71888a6bedb20e5be91933df8d3809735d78ffe9f10a2b88da31cf2c6f8b73a85dbe7bb31e498e5c30cafc0f4c71af98bac89388ca09b8d2feadd99950ab685a89917869493ad3499a982b12bf7e680b906c38e8fbd0fa0a5e1f52cb3bad0f92491f7cf8141a58cbe850badaec99928c0c3b89d209f80b6a53db295a5a93ab6c7adcd1581efbcd10ce0acbad929f3c1a9dd36c3d094f1118ef8a3f508edb5a1fd2680ca91812edde1e3b909a989f2bd0187c6f0c51e9adbdfc92aeaeacadd05b692d9e13fdcbcb7e91aa7e4c6ed28f1aefeaf03bcd78db33de380ebbb18aea8fabf24feb7e5d34291ccd4d739f089d2df14bbb1e1e31d98c9b49b3aabdea39f328a9ba1a70cd5c3b0ab19a5d29bbf36b8e78ac32e97a488cb08e2cc97cf17ac96cf9134bfabbe952c9de8bc9d06e990cba113b99fb6b530ccb4a5b928aaf1a3c102f699b2c511bfe3ea872ed2f8d98b26b1b5d7937cdde6970fc6a89dd92cd9bd8cdd3ba387c49f4f6cb20ac40391000604df0102feb7d6e503c5a496b104d2fd95c90599e9d59507fc88939142f284dd01d0cb83f50297b7c3c101f7a3efe902be90afb503cbe9aecd0492d5ee9906f4f4ac9507bbe0ebe149b79cf90190a3dcc505b3dba3ab05fac7e2f70788a0e28f07cf8da1db02b1a991d702f895d1a30485eed0bb04ccdb908704acc7bcaf04f3b3fbfb06818cfb9306c7f9badf01aa95aadb01f181eaa702fedae9bf03c5c7a98b029e9feeb702e58cae8303f2e5ad9b04b9d1ece7079bf0aae307e2dceaaf70b39bc701b79fdb9301978c87bb01ddf8c78702ebd1c69f03b2be85eb0694dcc3e706dbc983b307e9a282cb308bf49704d3c3bafd059aaffac906a888f9e106eef5b9ad01d191a9a90297fde8f503a5d6e88d03ecc3a7d903ccafd48104939c93cd05a0f592e505e7e1d2b149fdc2ad0190ea81f9029ec3819102e5afc0dd0788e787c307cfd3c78f5da9f8a701a496b7f30486b4f5ef04cda1b5bb05dafab4d306a1e6f49f02c59bed85038c88acd10499e1abe904e0cdebb5018482e49b01caefa3e705eea6eacd4f108bc72df4038b000806cc0107e5ed93c703d489f4c312a19ce7bb0e8fb9c8b710a7a2dea30c95bfbf9f03f1f9819716d0ef939314c7fdc3d110b69aa4cd0892d3e6c50480f0c7c10698d9ddad0286f6bea910d489b1a10cc2a6929d2aebc1e51389e1d3e10ae69b95d906d4b7f6d508eca18cc104dabdedbd13a7d0e0b50f95edc1b10d8cfbf1ef08fb98d2eb57d294e313b6c8a6df15ceb1bccb11bcce9dc7099987dfbf0587a4c0bb02feb2f0f915dda982f50db9e2c4ed09a7ffa5e9079f8dd6a7038daab7a30184b8e7e12764be0aaf01c6000601eb0106cf9397f703fdad95b306d4bbbb91030ef59c2d9a15000805c8010b89d3adad12f9faa1c10ae4deffa912d585f3bd0a9af6a3a1128b9d97b509f681f59d11e6a8e9b109e3c7de9b11d3eed2af09bed3b09711aefaa4ab08f4ead48f10e591c8a308cff6a68b10c09d9a9f0797b0bff70f87d7b48b06f2bc91f30ee2e3868706a8d3b5eb0e98faa9ff0683df87e70df485fbfb05f1a4f0e50de1cbe4f905ccb0c2e10dbcd7b6f50582c7e6d90cf2eedaed04ddd3b8d50ccdfaace904cb99a1d30cbbc095e704a6a4f3cf0c96cbe7e30493eadccd0c8491d0e10481b0c5cb275ed90a92030200890303048eb7e58302accd929706e8fababf05878fe7d3049dfd97b702bc92c4cb06f8bfecf30596d59a8704bd87fc9f02db9da9b30797cad1db05b5dffeef04cccdaed302eae2dbe707a790848f05c5a5b1a304d4b087ed02f2c5b58107aef2dda905cd888abd04e3f5baa103828ae7b507beb88fdd05dccdbcf10583809f8903a195cc9d07ddc2f4c505fbd8a1d90592c5d1bd03b0dafed107ed88a6f9068b9dd48d05e0a0cdc103feb5fad53ae0d4fd06d8f8d09105efe5fff5048dfbad894aa687b106e8be82c5068ef0e4dd04ad8691f169b0ec990787c8e7ad069eb6979104bccbc4a578f69ecd07978e99e106a698f0ab04c4ae9dbf0180d8f7e7079ef0f2fb06b5dea2df04d3f3cff301909eaa9b07aeb6a5af06d4e987c704f2feb4db01afa98f8307cdc18a9706e4aeb9fb0582c3e78f01beeec1b707dd86bccb06ec919395058aa6c0a901c6d19ad107e4e995e506fbd6c5c90599ebf2dd01d696cd8507f4aec8990783b99ee305a1cecbf701ddf9a69f07fc91a1b3078b9bf7fd05a9b1a59104b8bbfbdb4f0e87ab2c9a030204dd000665010685c4fcc7ab059dc4aa9cdb05aac4848db504c2c3b1e2e506c1aecaed03f4c29399c905ebc2c5c0f70297c194d3cf048ec1c6fafd01afc0c2a8ff3ac0968dd50b57890a880302008907c0bbf7cf7786d3eb05d2aecff9030cf6b62bf103030089000000000ad1dbbec9c105f682b4d2e50cded5c79dad0882fcbda6d158c4b28d850c9cf0cecea902e5bebae0f10ea9ead7a29503ebfbbf8ae70fb0a7dbcc8b05f8f5c7ded3019d9cbde7f70a92e9d986ab05b790cf8fcf0c9fe3e1da9707c48ad7e3bb06c0c0e6c5b301e4e7dcced708cdbaef999f03f1e1e5a2c30ce7af80c0f7088bd5f6ca9b0ef4a98994e30a98cfff9e870ffae68dbed90b9f8d83c7fd01e7daefdac50dac878c9be90681cf81829d01a5f5f78bc1088ec989d68903b2efffdfad0995868dffff04b9ad8489a30ba28096d3eb06c6a78cdd8f0ca8bd9afde107cce49187850daefa9fa7d727509309dc030200890002d80005040103030700010300810800210101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block4 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 2046 0x49b3faddc4e540949bd2e1b53888b8b9aabb2ee8d9aec78b20f98adeb28315b1b3f0f5e70fcdc8ba97d90afdd8f4e6810599edbe87f301ddf9ea82d149fdf8d69b0b1d9304fd030200894a00060ee2011ea0fd8b28bec1ff09dfeea713fdb39b13f7ae9f1e94f39332cffcfb09d3e4af32bdee8709c1d5bb1dfcdfa3289aa49728949f9b32b1e48f13d390b71df0d5ab22ffb7e52d9cfcd90ebea98118dbedf518d5e8f922f3aded0494da950eb29f890482cba10ea0909522db99fd2cf8def12cf2d9f503f6c1a918b1cb9122cf90852cbcad9903c094cd17fb9eb52298e3a92292dead2cb0a3a10dd1cfc917ef94bd0dbfc0d517dd85c92c988fb1039bf6e50395f1e90db3b6dd21eec0c52c8c85b9319ae7f3089ecfa71cd9d98f26f79e8326f19987318eddfb12b08aa31ccdcf97129dfbaf1cbbc0a330f6ca8b07fab1bf07f4acc31291f1b726ccfb9f30eac09302dfc58d0cfd8a8121b893e92bd5d8dd2bcfd3e102d3bb95178ec4fd21ac89f126baecab30d8b19f11f9ddc71c97a2bb21a684f52bc3c9e930d2aca34f018aaa0bdb02c2000b089101abebe7af04ee9d84cb01cfb4ac99031789fe338814000803b90145ccaf909b9d64e2e3e2ffed39cc8e87cb8358e2c2daafd303a1ada0e5fa8b21cbcbf6aacf0395acffdda9f1018b8f8af7a8d903fef0bedea7fb01aaa5bfca8da901f4d2c9f8a6e30b16b704db4d0007048d010018ebc7d14cc296ed1083bda543da8cc150a9a4cd3289f7e947c19aa129a1edbd1bb8e6c54f8fb5e112d0dc9946a7abb50180c7c134d796dd4a8eb9952bef8cb145dab3ff27bb879b3cf2a9d31ed2fcef2ba294fb0d82e89722ba8acf049addeb48a7d2f32a88a68f3fbfc8c721a09be32defb3ef0fd0878b2587a9c306e7fcdf4dc290db2fa2e3f744da86af26bad9cb3389f1d714eac4f32aa1e7ab0c82bac7508fafcf31f082eb47a7a5a32987f8bf35d790cb17b7e3e72cef869f0ecfd9bb28bb81890a9bd4a51fd2f6dd01b3c9f90e82e28541d9b1a1059ad7d938f1a6f52b889ffd0ce8f39922a095d10480e8ed10d080f944a6d09507e7f6cd3bbec5e903b3f1b7378ac0d34cc1e38b2ea2b6a73af1ceb31cd2a1cf3289c48713ea97a32dd5bef10fb6928d24edb4c506ce87e120b9afaf029a82cb1c85aa994f738d0aed02c2000705bf0191bd81fd04bead97910494e5a1db03118af92fa714000804d80104c9869107ece3850eb49ced11d7f9e105f683d50999e0c90fe19ab11384f7a506ccc2b709f09fab10b7d99313dbb68707f9bffb0b9d9cef11e4d6d71588b3cb0ad3bb830df797f714bed1df17e2aed30c80b8c70fa495bb15ebcfa3198fac970cd6f7a90ffad49d16c28e8519e5eaf90e83f4ed11a7d1e117ef8bc91b92e8bd0edab3cf11fe90c318c5caab1be9a79f0fb0f2b112d4cfa5069c9ab7276ad90ad701a1000603fb0107a7d1eaff70b8e3a304828befeb05caf5b68f05b782c7c306ffec8de70291bcccaf03daa692d301d5e480cb039ecdc6ef06b0a0d3b707f98a99db07e597ab8f01adfea3b304bfd1affb0688baf69f06ecefd9b135d6d1d503c7a9de9d059093a4c104fca0b5f506c589fc9901d6dabae1039fc48185019b81eefd02e3ebb5a105f5bec1e907bea8888d07aab599c1739c91e50484ef9ead05cdd8e4d105f7abb69507c094fcb902d1e5bb81049acf81a50486dc92d905cfc5d8fd619697c502a9ffdde925bdcbe101eea7928504fffa9ecd06c8e3e4f106b4f0f6a507fddabcc9038faafb9104d894c1b505bcc9a4c70785b2eaeb029783a9b303dfecefd703cbfa818b0594e3c7af26b485f701ef9dcc9b07eade889301b3c580b704c5988cff068e81d3a305fa8ee4d707c2f8aafb02d4c8e9c3049db2afe70581e792f906cad0d99d01dca197e503a58ade89039197efbd04da81b5e107ebd4c2a901b4bbbacd0298f09ddf03e1d9e48306f3acf0cb3c93e8ef01a0c8cc8102e9b292a503cde6f5b74f0feba82eca038a000a03fd01030301a1819dab4580c3b7178096bd030ef6d12dc6030317000703de01e2b4cabded04a7a399dfbd79c2dfa3b301beb1aec58305add8a5a5bb01b7e188cabf02c4e6ba8b8105ef9ee1c9e96ca293aeab248bb18fb90496dabaed930b5cbb0aaf03020089030305cfdbb9970688afecdb06f9d8d3e307b2ad87a701cdd0bafb0286a4eebf02f7cdd5c703b0a2898b01c9bd8cc3028291c08702f3baa78f03ac8edad305c7b4dca70680898feb06f1b1f6f307aa86aab707c6b0c49907ff84f7dd70ab90e501a8ffc4a903c4a5c5fd03fcf9f9c104eea2e0c905a6f7948d03c09297c503f8e6cb8904ea8fb29105a2e3e5d507be89e7a907f6de9aed6884b3f501a0d8e7b903b3d88c9d03ecacbfe104ddd5a6e90596a9daad07b1cfdc8107eaa48fc55bcaa8cd01949edc9107adbcadc907e690e18d57b6fa9501908badd903abb1afad03e485e2f104d5aec9f9058e82fdbd05aaad979f05e381cae306d4aab1eb078cfee5af01a8a2998301e0f6ccc702d29fb3cf038af3e79301a48eeacb01dce39e8f02ce8c85970386e0b8db05a286baaf05dadaedf306cc83d4fb0784d888bf07a182a2a107d9d6d5e54afceeed0183d1a2b1039ef7a48503d7cbd7c904c8f4bed10581c8f295059df38bf705d6c7bfbb06c7f0a6c30780c4da87079ceef3e907d5c3a7ad07f1edc18f4f0ddce12d9c03d500065b0100000303040005550105510105c5dde8b985039acce9ddd505d2efb68a9b03a7deb7aeeb03b29fdbefe305ed92d1acc703bfb1a9c0f905f583ccdda103c7a2a4f1d303c9f2ce81f105fcf4c88dfb0b46ac09ca03020089000003030750002a0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block5 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],85,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block3 (.cons rankNinePacked7V6component_49Block2 (.cons rankNinePacked7V6component_49Block4 (.nil))))
      21 2391 0x5d6f6f2f0ed0ec38cc6a9d90796fcbeb6f110839291efdd0a9787d5c2f913839da8fbe50bd78da188fd14c3a2f4c1e91397a99ae79102ff83bfbbbd14d7aee6ad9504bf898b81c117d7b9fdb99d07bf94a28dc913849a9ae108ff99edd3cd7386fffde309df9cd3b6cf02b38ccbc3e70b9fa29efcd305b397e2cfef0e9fadb688db06f39dae95f30fdfb381cedf0eb3b9a7f487179fcefbacf30ff3bef3ba8b18dfd4c6f2f712f3ca8ac69302dba4af9abf14b3cfd68c97049ba9fae0c310afe2c8fc8f17bcedd0bb11efe894c29301d7c2b996bf14eff3abce9b04d7cdd0a2c716aff8f7949f0697d39be8cb04ebd9c28df30dd7ef95c6df06abdf8dd3f70f97f4e18ce309abeaa4dfff1297fff898eb0aebeff0a68313d885c3deef0bcbf2d6898514b888a9c1f10d8bf8a1cf8915f88df587f5108c83b8db9118f8998c93fd11cc8984a19501b3e3a8f5c107e9cf9ae908f3ffa2d3d501c7ef9ae0ed0ab484ee99d904c7fab1ecf50db49085a5e10687fffdb2f90ef495d0ebe506e882e395fb0fd498b6cee708a888aedbff11949e8294eb0ba893c5e8871494a999a0f30ce89991ae8b15d4aee4e6f70dc89bf7918d16b4b1cac9f90f88a1c2d79117f4b7968ffd0fe8a4a8ba9318d4b9fbf2ff10c8a78e9d954f2dbd05fe038003dd000805b10101bd819794a5c565a7c7c8c4950189a1d0a3e7db31c880d886ab02f0e3c2dcd7a321e2c2c2ec8702bd83fbec99b90291979486a8e169d6d3f9b39301b9bdc4bac7b13de9ec93c2bb0b22d005a34d000604dc010700030322ded7c71699fc8329c4bd8103018df60c86030300891a00060df901030307f201c1008269d7f8cdfb60e48789ab12febcf2e50a8acbae9534dcf3a99d45cc8ec4b94e83dc928711c9d18ddf1a819edbad08d5dfc98f4dc7b89b850b19e5ae34c40302008949000c0dc2010dc188c0aae51b88afbee4b115fdd9aed58903abdca08c9506ddd6fea79114a4fdfce0dd0f9aa7ecd1b51ce1ceeb8b8119b09887a2a906de9af8d9b501d3c4e8ca8d0f9aebe783d912cce6c59ed520948dc3d8a11b89b7b3c8f908b7baa580850f9b8de49ceb1ce2b4e2d6b717d7ded2c78f0585e1c3fe9b08b7dca2999715ff83a0d2e310f4ad90c3bb1ebbd48efd871b8a9dab94af08b8a09ccbbb03adca8cbc9310f4f18af5df14a6ebe990db01d4eedac7e71ce3bcd7baff0a91bfc8f28b12cf98ac80f72096bfaabac31b8be99aab9b08b9ec8be2a70bebe6e9fda319b38de8b6ef14a8b7d8a7c701d6bac9ded31ebea7f2f8bb0becaae4afc706e1d4d4a09f14a8fbd2d9eb17daf6b0f4e70588f9a2abf32097c79f9f8b0dc5ca90d69714a99dcff2fd01d7a0c1aa891ce5eebe9da10a93f1afd4ad0dc5ec8defa91b8d938ca8f51682bcfc99cd03b0bfedd0d92098ad96eac10dc6b088a1cd08bbd9f892a5168380f6cbf119b4fbd4e6ed06e2fec69df901d8a8b68ed10f9fcfb4c89d1683a2f3e58303b1a5e59c8f1ebff3e28fa70bedf6d3c6b30f9ff1b1e1af1ce798b09afb17dcc2a08bd3058ac591c2df0bee98d0dfc519b5bfcf999114aae9bf89e901d8ecb0c0f508bcbfefdddb1683e6ee97a71ce7baadb48d4f1fb2058f02e103e100084d0125eec7dec57ed9818e9527a8f787db018093b0b7ab0285b386bee32a9dd5da870286edb5e7f902b3a2d2bfe1048ff2b2cdd3038c8d8befb104bca7cfa5bb0b198304d902d445000804ae010698aef783c6fd5ca4daefd3e902aec4afe981c10397d49aa5d8ad018089a884c0c901e99992c197b503bbb8e7bac58d04a4c8d1f79bf90399f297a7c7e104838281e49ecd05d5a1d6ddcca51997bac9d99104a6e6cef98bad058ff6b9b5e2993cfc87dec5f101a68bf29b9cdd01dad3e7b9c89302c3e3d1f69eff049683a6efccd704ff9391aca3c302e7c89f8b8bdf03d0d889c7e2cb05a2f7dec190a3068c87c8fde78f0581b18eae92f705eac0f8eae9e30197c6c793cdbb0280d6b1d0a4a7068ea5c5ffd6c3529ba9ebe3af02a4bafee59187038dcae9a1e7f305a9d1d5c6debf0692e1c083b5ab01bfe78eac998302a8f6f8e8efef11ac86c7d88b7abbf184aef702ccdbc5fddccf03b5ebb0bab3bb02ab94f5eadfa30394a4e0a7b68f04e6c4b5a0e3e705cfd49fddbad303b889adbca2ef04a19997f8f9db05f3b8ecf2a7b337aed0deb49f6bf6c5fcdfd501d586b0b9b6c103a7a685b2e4990490b5efefbb8501f8eafdcea3a102e1fae88afa8d04b49abd84a7e5059daaa7c0fed10492d3ecf1aab904fbe3d7ae81a528e9a5d6e4fd0191f99093bbe9059fc8a4c2ee850688d88effc4f101b5dddda8a8c9029eedc7e4ffb502d3b5bd83aaeb03bcc5a7c081d7058ee4fcb9afaf05f7f4e6f6869b03e0a9f4d4eeb704c9b9df91c5a3069bd9b48af2fb5fcf97f6ffe70194978d95ab9d01fda6f7d2828903cfc6cccbafe104b8d6b78886cd04ed9eaca6b28305d6ae96e388ef068af68c81b4a54f10ce048f02c8030200890303060005acf7c3ddef0b88b4e6d68b04f2c39ac6c30ace80bdbedf03fddac897eb09d997eb908703c3a69f80bf099ee3c1f8db03a68c8ab4e90981c9adad8502ebd7e19dbd08c7958495d901f6ef8eeee507d2acb1e78101bcbae5d7b90797f888cfd510e5a1a9e2dd04f3f2badaf910aaed80cbb104b9be91c3cd0fb684ae9cd903c4d5bf94f50efbd08585ad038aa195fdc90edeb5f0b9d702ed8781b1f30ea481c7a2ab02b2d2d89ac70daf98f4f3d301bdea85ebef0cf4e4cbdca70183b5dcd4c30cd7cab790d1669bc888ed0c9d968df9a52be79ef1c10bfffbf9adcf0ecd8aa5eb0be2e1e4e1f92751bf09ab069a000601f10109d4bafc99a50ecab1f6bed90683809e89c10af8f798aef51193aaaee9f903d681dc8fad0dc1efd0da9504c6fdffc90bd992a1d2a310cf899bf7d70887d7c3c2bf0cfdcebde7f364e287a2f705dad981c8ab0fc6c6f6939302899ea3b8c70fe2c0ecc49f02a59899e9d30c91868eb4bb1186fd88d9ef04ee90d294f309e487ccbaa7019cd5f4858f0692cceeaac311e79891fd9d04a9efbfa2d10e95ddb3edb958b4e192ed06f2e7f7cdf10be8def1f3a503a1ad99be8d0897a493e3c101b8cfeab69b06aec6e4dbcf109ab4d9a6b702dd8c86cbeb0eb1d7aa9ec574aed7c3f90cc8f9fb96d3274ce7099001eb00064d0106c9c4ca8fb3068ff2beb5e307ddbba7d7ad07a3e99bfddd06cdae8ab7a50285a694e7a107e1a4e7ff9f07c4bbe292b705a0b7e7aab5078ae9d6b8e70583cee1bdcd0b46cf098803020089000001034f00061601081201060e0101080081040006080103030200270101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block6 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],111,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 1774 0x592b2f5f0b9bb01f5dfc1fbb5cf01a5a0e6d5bf9703f1b5bfa4cccb059ccce1a7ed8f01fff9adb2e9a301afbad28cf2eb03fbcfaadc809f05b180b896d4b70294ad84a1d0cb01c3eea8fbda9304908381cae7c705bb9aa3ce888b029ec6efd9849f01ce8894b38de7049a9ced829b9b05c0a799a9e1f502a3d3e5b4de8901d3958a8ee7d1049fa9e2ddf58505cac184e195c902adedd0ec91dd01ddaef5c69ba504a9c3ce95a8d905def4dbcffcf102c2a1a7daf98501f1e2ccb582cd04bdf7a584908126bac39fa502ccbb9392acd901fbfcb7ecb6a104c89190bbc3d533a7d3d8a1c902ffbcaca7aefd02aefdd181b8c504fb92a9d0c5f93dc1bf8fd59d0389d697dee2d102b997bcb8ec990585ac9587f9cd51f595febcc5039e89eecdc9f902cdcb93a7d3c10599dfebf6e0f55c8f81b5f09903a8a3da84fdcd02d7e4fedf879505a3f9d7ae94c9619bf791ca8303adb0cfe0d7b702dcf1f4bae0ff05a986cd89eeb36bb5e2c8fdd703b7cabb988b8b02e78bdff294d305b3a0b8c1a2877fe9b9b7e4ff03cbfe9286f2b302fbbfb6e0fbfb05c7d48fb089af018a83a4ef98d303d697fdbea6870385d9a298afcf05d1edfae7bd83018f909acaf2bd03dba4f399fff1038ae697f489b905d6faf0c396ed0199aa8682a69103e5beded1b3c503958083abbd8d05e194dbfacac1019eb6fbddfffb03eacbd4ad8daf039a8cf98796f705e6a1d1d6a4ab01a3c3f1b9d9e503efd8ca88e7990595e2f6b0adf34f11fd04a502d104a7000601d001060001dcf28fb910b3cc8ebd11ccb9bcc5048eccebc9159781c6dd07d994f5e108f282a3e917c8dca2ed02dfc2d2af11b69cd1b312cf89ffbb05919daebf1699d289d308dbe5b8d709f4d2e6df18cbace5e304e4e3d89b13bbbdd79f14d4ab85a70796beb4ab189ef38fbf0ae186bec30bf9f3eccb1ad0cdebcf05e7b49b9114be8e9a9515d6fbc89d08998ef7a119a1c3d2b50be3d781b90cfcc4afc11bd39eaec506ea84de8715c0dedd8b16d9cc8b93099bdfba9710c78cb9d903899fe8dd0ab4cce89f27589809db03020089030304bea3d29705f9acfd9b01bca3d1c302f7acfcc702ebbfd1fb04a6c8fcff079cdbd38701a4c8fcab06f993d3a3018180fcc703f793d2cf05b29cfdd305a6afd38706e1b8fe8b02a4afd2b303dfb8fdb704bcfdd2f905f886fdfd01bafdd2a502f686fda902ea99d2dd04a5a2fde1079bb5d3e901a3a2fd8d06f7edd4857fdafda903f5edd3b105b0f6feb505a589d3e906e092feed02a389d39503de92fe9904bab1d4bd05f5baffc101b8b1d3e902f3bafeed02e7cdd4a104a2d6ffa50798e9d5ad01a0d6fed106f5a1d5c97d8efeed03f3a1d4f505aeaafff905a2bdd5ad06ddc780b102a0bdd4d903dbc6ffdd04b98bd59f05f49580a301b78bd4cb02f294ffcf02e6a7d58304a1b180870797c3d68f019fb0ffb306f3fbd6ab7be8ffcf03f1fbd5d705ad8580db05a197d68f06dca18193029f97d5bb03daa180bf04b7e5d68105f2ef818501b5e5d5ad02f0ef80b102e581d5e504a08b80e907969dd6f1019e8b809501fbcfd5d703b6d980db06acebd6e334d9808701929dd5c902cda780cd03aaebd68f4f0d8bd82aac04dd000602c00100003598809b9306ad90e68dbf019ab594a2970792adfa94c302e4efbcb09f08dce8a2a2cb03ca8cd0b7a309c285b6a9cf03fcdb9abae509f4d480ad9104e1f8aec1e90ad9f194b49506acb2d6cff10ca4abbcc29d0791cfead6f50d89c8d0c9a10b8be1cefa89018d979cb50bf0fee3818d66aaaba3b90dbbb98b8f9502b0e4d3b1c10ea0d69f9699039681e7b8c50ed3a4e999db03c8d0b1bc870fb8c1fda0df04adedc5c38b2f87dee705f8a7edd19365cc9be5eb06ddc581d89701989ae5e9ad079093cbdbd901fdb7f9f0b107f5b0dfe2dd02b086c3f3f308a7ffa9e69f02e2d58df7b527538f09c00302008901ef000602c70102e6aec0f0d5068f8c9baba502c5f5d8facb05eed3b3b59b079291fa9d93028584898eb706f1d992a78904ecb9fed4b102a5f3868d8361fbd7af8120d3f2baab0b4cb609b745000601f20132e7e996bf06f4fae1f59b01b99acf82d307fbadc7e1af03c6809adafb0a889393b9d704ccb380c78f0b8ec5f9a5eb0eafcfb5d59902b1dcaa83f50fb6829bc1ad03b88f8ff08911c2e7e799d505c4f4dbc8b10994c8d5e906cba7c1b4c505a992c5f2cd0beba5bed1a906afc5abdee10cf1d8a4bdbd08bcaaf7b7890efebdf095e509c2dddda39d1084f0d681f965f48e81a707a88786e08301eca6f3edbb08aeb9eccc9703f98cbfc5e30abb9fb8a4bf04ffbfa5b1f70bc1d29e90d30ee2dbdac08102e4e8ceeedd0fe98ec0ac9503eb9bb4daf1078ca4f18a9f0dceb7e9e8fb10efc1a698a92746ac098e0302008901f000052401083801131c01081401070100070101081201100e0103030000010400810800150101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block7 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨103,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 3698 0x2bf84f8d19ad528b8f188b1e56af1d683848b02c4d1ade4b1db019af5928c9fd301b2f6f090edb703b78dcee89fc933d1dbaedff102b7e8ba869283028db1b3908dc103a4d8a5f6e8eb0b1ddb054e00050cfd010514c9010304e4da8d16acd69907b9c7b303018cfd0be913000a14a901059b01c1008203a6bce3df2ddf989b02cafeb3a90317c2c833c61a000811f6011d96e6869be0cd19f0e9f9faccb913a4f1e1b8a4910ffef5d5978ffd1de28cf2d3d1d91abc90e6b2bdc513f098cdf0959d10ca9cc1cf818957d6f0e18db11bd2debfa29fdd1586e6a6dff7b511e0ea9abee3a101a2fddd98febd1c9e85abda90e915d28d9397e8c112ac9186f6d4ad01c8d193b4f7831cc3d8e1f689af15f7e0c9b3e18712d1e4bd92ccf30293f7ffece88f1d8effceadfabb16c387b5ebd293139d8ba9cabdff03aac5d8dccaa704c9ccbbb69317d9d58edbb4ab14b3d982baa09703f5ecc594bbb34ff0b8f3a79f18a4fbfb93a5b714feffeef291a306eeaee3abf0ef03c8b2d78adcdb1b9dbe99aadaf317f7c28d89c6df07b9d5cfe3e1fb0493d9c3c2cde71be8e585e2cbff18c2e8f9c1b7eb08d0a3a8d3c49305aaa79cb2afff1cffb2ded2ae9719d9b6d2b19a83099bca958bb59f05f5ce88eaa18b1dcad9cb8a9fa31aa4ddbee98b8f09c19dcba7ade5069ba1bf8699d11df0ad81a697e91acab0f58583d50a8cc4b7df9ef106e6c8abbe8add1ad092fbe2b51b95d7e1bcf4e10ba39290cf818907fd9684adecf501b19debebc4cd1caca5baacd6f90beeb8fd86f29508c8bcf0e5de8101fcc4d8a3b5d91cf7cca6e4c8850c948cb3a2eadb08ee90a781d6c702a2988ebfae9f1d9d9fdd80c0cb0cdfb39fdadbe709b9b793b9c7d302edbefaf79fab1de8c6c9b8b1d70d8586d5f6d4ad09df8ac9d5c099039392b19397f11e8e99ffd4aa9d0daada8c92ccf30a84ddfff1b8df17c2a1e79281f54f16ee04e104aa00070fb801002394d6bf0f88ee9b0582fa890375a70afa03030089030301f901ab008204c7a0a3f303a0c5bc87538fecaf06dfd186a31e8aff8706aacc98fb03dd96c9a302b6bbe1b706b298b8ef058bbdd18302be8881ab0197ad99bf028983948362a8ac9705c88ede9f04a1b3f6b303ce86c2bd02a7abdad1078d928cd905e6b7a4ed06d88d9fb105b1b2b7c502e3fce7ed01bda2808105b8fed7b90492a3efcd01c4ee9ff51e93b889018fe9b2cd079caaccc104cef4fce903a89a94fd01dbd2ffd134f897e5059adec9ed03f483e28104e5d9dcc503befef4d971c9a58106fe8abef503c6cb94cd029ff0ace10785d6dee905defbf6fd06d0d1f1c105a9f789d502dcc1b9fd01b5e6d29162b99e9b06eefab88f04a1c4e8b702faea80cb03ecbffb8f02c5e593a307abcbc5ab0684f0ddbf02cdb1b39701a6d6cbab068cbcfdb304e5e295c705d7b8908b04b0dda89f01e3a7d8c73cccf0db079cbbbec505f5e0d6d903a8ab87810281d09f9502f3a699d901cccbb1ed06b2b1e3f5058bd6fc8904b8a9c8930391cee0a7449990cf06d0daaac305fdacf6cd04d6d28ee10483a4daeb4f11b4ea2fe103a6000804de0101edaee9a10fef89f4c51581e6da8d0c92e8b4b10dc9a3d9e504daa5b48909ed8299d17e83f3f513b79e92870ac89fecab0fdafcd1f306ebfeac9708a2b9d1cb16a494dcef04c69891b712c7f39cdb08e9ca81d316eba58cf7058da8c1bf138f83cce314c5bef2970bd6c0ccbb10e99db28307fa9f8ca703c2dff9b911c4bb84dd16d797eaa50de899c4c90f9ed4e9fd06afd6c4a10bc2b3a9e902d3b5848d158ccfa29f0c9dd0fcc311b0ade28b08c1afbcaf0489f0a9c1128bcbb4e50dd48ca1f7276cdf0ae401c7000604dc0105cda4e1cf05e0b7d8930686ddc59b0699f0bbdf06f9cf8cb3078ce282f707b387efff12fee4e3029f87e09b02b29ad6df02d8c0c3e702ebd3baab03cbb28aff03dec581c30484eaeecb0497fde58f47f99fc15b8c96850181b2838d0194c4f9d101f4a3caa50287b6c0e902addcadf102c0efa4b504ccf89fed04e08b96b10586b183b90599c3f9fd05f9a2cad1068cb5c19506b2dbae9d06c5eea4e105a3da9ee505b6ed95a905dd9382b105f0a5f8f506d084c9c906e397c08d0789bdad95079cd0a3d901f5bd9db10288d093f502aef680fd02c288f7c103a1e7c89503b4fabed903dba0abe103eeb3a2a51eaedcd731c1d39b57e7c0a36afab6e701cad987bb01ddebfdff028491eb870297a4e1cb04a3addd8304b6c0d3c704dce6c0cf04eff9b79305cfd887e705e2eafeab068990ebb3069ca3e1f702cc9f9ca902dfb292ed0385d7fff50398eaf6b903f8c9c78d048bdcbdd104b282aad904c595a19d7590dbcf0188a3d29301aec9bf9b01c1dcb5df05a4f3f1f105b886e8b501e882a2e74f1092922f830302038b000707c801bbd4abcb0ea4b7eed70c8095eaaf16e8f9adbb0593afddb70ffc93a0c30dd7f19c9b4aebd4e705ff9db6ad10e880f9b90ec3def59101b6d9addd07d6f8e89912bfdcaba5109bbaa6fd038eb4dfc90b86afcbf115ef938efd13caf18ad506bdebc3a10cde8afddd17c6eec0e915a2ccbcc10895c6f58d0dc9f8d6d33cf38f9f168eba95b70981b4ce830fa1d488bf0294cec18b17e695c7a30ad98fffef108dc1e1b50380bc9a815c9a95d90bc4fdd8e510f9afbaab03eca9f2f709a0dbd4bd2766be0ac601c4000603d10106f6b0c7a501e38eecd106a383bae9018fe1e09504fca9a1f1079ca3c8fd04a8fc95b506c8f6bcc101889ad78903a894fe9534edcacd02d4e7f1d906c1afb3b501ae8dd8e105ee82a6f95ae0cca501eadddfeb048ad886f70197b0d3af03b7aafabb07a3f2bc970290d0e1c306d0c5afdb01bda3d58703afe3f1af05cfde98bb02dcb6e4f304fcb18bff01b5dccbfb03d5d6f38762afbfbf0382a9e6cb06b9f094b701a6ceb9e305e6c387fb53a1ada704bfe8ef8306dfe3968f03ecbbe2c7068cb689d34bdaa49b02ebd4cba707abc999bf0298a7beeb0684ef80c771cda5f305b1c1f48b1ea099b701ae9dacfd03ce97d4895af0a0c102faeac7cd06e7b289a901d490aed5069484fced0180e3a29902f3a3bec105939de5cd029ff6b28504bff0d991799c998d039996c09925ef8cd102c5e9b3dd03d5e6c7a305f5e0eeaf0382b9bae705a2b3e1f301dbdfa1ef03fbd9c8fb0188b295b303a8acbcbf04b8a9d08506d8a3f79103e4fcc3c90684f6ead50794f3fe9b0281d2a3c70391cfb78d4f0f9b9d2dfe0302038900065f010a9db3a79d09c1e7f1ed0a9889c38309bcbe8dd30399bebe8b0a8db5facf039494d9f107fffdbed90186dc9dfb07a4b289a905f2c582e30b5e9d0abc3c0006028f0103cce2ba9906ea87acbd04df8be4df030dfeb42dd3150008028f0104f4e68eec9706b6badcded309b9e3f8c3cb0afbb8c6b68703bfdad8abb30581afa69def0884d8c282e709c6ad8ff5a302e594fd8b8104a6e9cafdbd07aa92e6e2b508ebe7b4d4f101b089c6ca9d02f1de94bcd905f587b0a1d107b6dbfe948d0dc9f7cd8fd507c7a7bb91038af0c3a08904ccc59192c50c94ec96cef10dd6c0e4c1ad01d5e58cdfa50397b9dad1e10bbaa6bbaebf0cfbfb89a0fb7b9fb1bef302bcf3ffb1af0a859b84eddb0bc6efd2e0970eca98eec58f0187e8c8f0cb09aad5a9cda90aeca9f7bfe50defd393a4dd2da2edd09908d08fceacf70a91e49c9fb303b0cc89b5912756df0a8e0302008903030784a3a8c70590bbdb830496c7f4a1030cf08f2c8c030300890000028d000607ca0103e0cbc7f48b09f7e1e0a2ff16a68e9180e71cbda4a9afdb0bf198a1c99f1288aeb9f8931eb6daead5fb24cdf18384ef1c92b1d4f3c722a9c7eda2bb2ed7f49e80a305af8fb4de9724a2feaec8db2aba94c6f7cf07a8c5f684b70dbfdc8eb3ab10cba79acae516e2bdb2f9d92390e9e3d7c129a7fffc86b518dbf3f49ff91ef38a8cceed2ba1b6bdacd501f8d1d48ac928fd8da7caa12f94a3bff9950c82d4ef85fd1299eb87b4f101cddeffceb507e4f597fda91493a1c8db911aaab7e18a852aa0debff89977f9d6d68d0da6a687b3f513bdbc9fe2e902f1b097fcad0988c6b0aba115b6f2e189891bce88f9b7fd1392c9cba6d519a9dfe3d5c925d88c94b3b12befa2ace2a51ba396a4fbe921baacbdaadd2de8d8ee88c504bff484e6b907cbbf90fdf30de2d5a9ace71a9181da8acf20a897f2b9c30fdc8bead38715f3a28381fb22a1ceb3dfe328b8e4cc8ed71ffda59dfdaf2694bbb6aca30382ece5b98b099a82fde7ff288df1f7d2c32ea5889081b70b93b9bf8e9f11aacfd7bd9314b69ae3d4cd1acdb0fc83c126fbddace1a92d92f3c5909d1cc6e7bda9e122ddfdd5d8d52f8caa86b6bd05e3c59d94b108ef90a9abeb0f86a6c1dadf1bb4d2f2b8c721cbe98ae7bb24d7b496fef52aeecaafade92dfa95bbc5a34f4ca109ed03de000603e2010fc6a9e799b502d5c5e586c11a9ae9ffced90daa85fdbbe52fc3eab0b9a122d386aea6ad08f1beaa80c52da7c6c6dbd10cf193859cf92f838a8517c5d39dd29d0ad4ef9bbfa92ceed3cebce51ffdefcca9f1069ca7c884892ad2afe4df950bc6c7d49edb2ffccff0f9e7169b87ecd3ff09aaa3eac18b2bc4889dbec71ed3a49babd304f1dc9785eb29a7e4b3e0f708f1b0f2a29f2da7b98efdab13c5f18ad7c306d58d88c4cf28eef1bbc28b1bfe8db9af97029cc5b589af26d2cdd1e4bb03c783aea9a727fd8bcb84b30e9bc3c6decb01aadfc4cbd723c4c3f7c99316d3dff5b69f2e99848ffeb721a8a08debc371ecccaceb25a7f4e987f70bc6ace4e28f2ffcb581bd9b20efad95ccd713fec993b9e32bc3edae81fb1ed389abef8730ee8dba9ccd23fda9b889d90a9be1b3e3f12ed1e9d0befd1fc4e1e4ceb912d3fde2bbc52a99a1fd83dd1da8bdfaf0e92e98f6d8a09121a892d68d9d07c6cad1e7b52bfcd2eec2c11cefcb82d1fd0ffee780bf8927c48b9b87a11ad3a798f4ad2ceeaba7a1f31ffdc7a58eff069bffa0e9972ad287bdc4a31bc4ffd1d3df0ed49bcfc0eb2699bfea898319a8dbe7f68f2bc3dff6a3d51ed2fbf490e104f1b3efeaf929a7bc8cc6850a9bd3fc85cb2ed1dc98e0d70fc5f488a09d4f47d909d5030200890000030307000103008103ea00290101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_49Block8 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 877 0x682c3dae98b01a9bcb7f2c7bb02b8bf8dc7aa8503dbf981df88b501c7e0cdd2fd8d039488fef0d38903fa9d97bfbe8742caef9bd4af01a8df87eabfad01e684e3b3b2df01fabc81f6aec50b18a304f450000604b60107002c8bf1f93680e5fd1280a1ff037cc80ba51300062c010392c79a9b05c9e5b0e706e5b4bc8d0312bed9319b15000803bf0108d4c4c10173bc0b8e03030089030304a2e9a1a9078395d8c50590d2c59d3de2fad906eca58d850299b5c2c126f2af9903879ee6b504cc80e2dd07acad99f905b9ea86d166fabc8d0795bcceb902c2cd83f55089f0cd03b0b6a7e90186fec2c703e7aaf9e301f4e7e6bb04d5949dd703d0baaea306b0e6e5bf04bea3d297079ed089b301b09683fb0490c2bb97029dffa7ef04feabdf8b03f9d1efd706d9fea6f304e7bb93cb14cbc9870282c586e304e2f1bdff02f0aeaad705d0dae1f304cc80f2bf07acada9db05b9ea96b366facbef02abdcc897058c88ffb30399c5ec8b05f9f2a3a704f598b3f322a8e9af05e381d7e70190928da30699f6a9e101c786df9d0787dfcdd502b4f0839101b09693dd0490c2caf9029dffb7d104feabeeed06c38deb9501f09ea0d107b0f78f8902de87c4c501d9add59104b9da8cad02c796f98505a7c3b0a102fe8bcaff05deb8829b03ebf4eef306cca1a68f05c7c7b6db74d7ec9706b5b0dacf01e2c1908b06eca5acc90299b5e28526f2cedd03879f85f95de7a0d703be93d7f30194dbf2d14f1191f930ba03020398000a7f0104ee89eafd04999ec0d103eee8ebbb031093d62fb11500085e0104d585bdcb05cfafcffb01c799a6d502c1c3b98503f982d4cd0591f7abc96b96bdd701a8abc6ef06e8818bdd02a2d5d99f07a59694f50b64870ae503020089030301f592938f068dd2d2cb04c0a4f1b9030eed932f8556000c210105c7eae8d101a9e0d19502f4a9c6a7030dd6882db703030089000000000303030307006289dcb7cd04ac95f4d6bd249eefbe9303eeab87dd830684a09290fb05db83c9bfff05c6b5a597c104929e97acc903fdcff3848b01a9effbd6d902c9b8e599930b50fd0a936800064d01019cd0a1a9b303a8c49ca4a302d4aff58aed04e0a3f085dd04c9afba8ce505c3ef9ccde106818f8dee9f03dea6dcfab7049bc6ce9af505ea9ad7f5a701f8de9da78d0b4c9009fb030200894b000608010303000003030700010800810c002b0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block9 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],99,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block7 (.cons rankNinePacked7V6component_49Block6 (.nil)))
      24 3721 0x3fd97ad93eb19918293b99f07f0a894dfb71d8492fb84eb0fd6c9e3f6cf07869ce4c9db13c9dacbc29b0af9adcc95a709a596ebe9ef54e9ecbcfb0d98a7d3b5bb04c7fad488c714fec9a2ccd30cae9ca39fdf18f1da8a989f10a1ad8aebab1aeba2bdfe85129af5bed1917a9bbff7a9168e86a69cdd08e0bd8f8ec110908fe1cd0cd3cdf6da8d0483a0f7ad9902af8a9781e117c2f4fda79506a29afecdad1bb685e4f2e10e88bccde4c505b88fceb7d111fbcdb5b09109aba0b6839d0cff8994ade904aedc9580f510f299fbf9b508a1ecfcccc118d8bbcb90cd10888ecbe3d91ccbccb2dc9913fb9fb3afa512a788d383ed09d6dbd3d6f9169a99bacfb90dc9ecbba2c51ca3a494a915b08e8ab9dd048fb48bdff519a39ef285a90688fcbfc5db1b9ce7a5eb8f09fc8da791a701abe0a7e4b311e2aef6a8bf099281f6fbcb15d5bfddf48b0d8592dec7970bb0fbfe9bdf02e0cefeeeeb0fa48ce5e7ab06d3dfe6bab7178aaeb4fec30eba81b5d1cf1afdbf9cca8f12ad929d9d9b1cf787d0aff514a6dad18381038680d2a9991899ebb8cecd0aeca2a1c0b1029bf5a293bd0edfb3898bfd068f8689df8910d8fbbcf1e30888cebdc4ef14cc8ca4bdaf0bfbdfa590bb16c5d4d8a3950df5a7d8f6a118bf9d8c88fb4f21fc05aa02eb03dd000851010299b2acfa8b0491deb9c1e30485fad8c0dd019bb5efdead01debfc7f4ed02fc9abaa3f903cb87f3bbbf0295e5bf8aa702e4d2f8a1ed048e91cbd1ff01afb0c3f0d50b1b8a04f102dd49000604b10106000788ccdddaa3b703a9f4ba9da8eb1bed80b89a92c3188ea894dd97f705b4eee3acb2fb01d696bfefb8af1a99a2bdeca28716baca9aafa7bb028db2eed0d2831eaf97908ab6a716f1e6c990c18f13938ea5d3c6c339d4f4a2e1c71cdbb995dcc5eb159e88cee2d0d311bfb0aba5d6871fd0a2bc82c8991bf1ca98c5cdcd14b499d1cbd8b510d5c1ae8edde91dfcc4c1d4d7dd1a9dec9e97dd9112e0bbd79de7f90f81e3b3e0edad1ad588ccf8f6e516f6b0a9bbfc990fb8ffe2c287810bdaa7bf858cb51981aad2cb86a915a2d2af8e8bdd0de5a1e89496c50a86c9c4d79bf910ded4eee5d3fd0cfffccba8d9b105c2cc84aee49901e3f3e0f1e9cd0f8af6f4b7e3c10bac9ed0fae8f503eeee8a80f3dd1095e6c3f9910be3baffdc82c90884e2dc9f87fd47b295a592e51ce996b6def7890a8fdd85ae928d06b184e1f197c11ef490dfee81991b95b8bcb186cd09a5ee889799ef05c795e4da9fa31e8aa1e2d788fb1aabc9bf9a8eaf07d2908de9a9b303f3b7eaacaee71cb6c3e8a998bf18d7ebc4ec9df304aad4998dc8bb4bfbf5d0cdef198f87f3cdb7c715b0afd090bcfb02d6f69edfd7ff1ef8dac099bca317bba9f99fc78b13dcd1d5e2ccbf01ed87a1c8dfe11e8eebc382c48516d1bafc88ceed12f2e2d8cbd4a119a9a79aefa51cbb8dc8d4d3c914fddd81dadeb1119f84de9de3e51faff6eefad5f71bd19ecbbddbab1493ee84c3e69310b595e186ebc71ec687f1e3ddd91ae7afcea6e38d08f7e59a8cf6af4f15cd04d004ab00060398010700158ac2b8e306ab8f92f72f9fd98f9f20c0a5e9b31d96d5f4970eb7a2ceab37abeccad328ccb9a4e72daefceaff1ecfc9c5930190e2f9bb38e4e09bcf35bb90a6b326dbdd80c7099cf6b4ef40f0f3d78316a7c1e08d07c88ebaa130bcd8b6c921dda590dd1eb3d59bc10fd4a1f5d538c8ebf1fd29e9b8cc912ecbfc92a91fecc8ecbd02ade2a0e53a81dfc2f936d88fcddd27f8dca7f10ab9f5dc99428df2fead18e1c0aee10a828d88f532f6d7859d2497a3dfb120edd3ea95128ea0c4a93b82eac0d12ca3b79ae53185fae0fd22a6c7bb9104e7e0efb93cbbde91cd39928e9cb12ab2daf6c50cf3f4aaed44c7f1cd8119febfd68b0b9f8cb09f3493d6acc725b4a386db228ad391bf13ab9febd33c9fe9e7fb2dc0b6c28f32a2fa88a723c3c6e2bb0684e096e33dd8ddb8f73aaf8dc3db2bcfda9def0e90f3d29745e4f0f4ab1b9bbefdb50cbc8bd7c935b0d5d3f126d1a2ae8523a7d2b8e914c89f92fd3dbce98fa52eddb5e9b9049483f2c33be88194d71ea99ac8ff0fc9e7a3932bb3e5f49d1cd4b2ceb138beb19fbb4f6eec0ad30392000601f00101dc01a4008206efd2a7c7068ef8b6a30284fdbce10310ba922eb61b000806c70117fda5a7c30cb58cd48f0dbeb0868701f697b2d310da9a9bef059281c8bb069ba4fab312ece0ffdf7beaa9d50dcda6af810ed6c9e0f9038eb18dc511f2b3f6e106aa9ba3ad07b3bed5a51484fadad103ac9ddfb90ffdd9e4e51186fd96dd05bee4c3a914a2e7acc508daced99109e3f28b8916b5ae90b504c4b7baab1195f3bfd7129f96f1cf06d6fe9e9b15bb8187b709f2e8b4830afc8be5fb17cdc7eba705dcd1959d12ae8d9ac913b7b0ccc107ef97f98d0e97f5fbe302cfdda8af08f8bbab852766e10abe01c7000604de010594b6988d02e4fdfcf905b9a9c8b10389f1ad9d068390a8f903d3d88de506a883d99d03f8cbbe892da8c8f105b18cafbd529bf99505d5ffdfe1019c82d9dd069fe6c0a901c0f68a8106c4d9f0cd05acfde38302fdc5c7ef05d1f193a703a2b8f893069bd7f3ef03ec9fd8db06c0cba49304919388ff45f093e705c9d3fab36ae3c48b05eec7aad701b4caa4d306b8ae8b9f01d9bdd4f706dda1bbc305de8cf8ef03aed4dddb068380a99303d3c88dff06cce789db049daeeec706f1dab9ff04c2a29eeb76ffa9d305fae3909f019bf2d9f7069fd6c0c301e5d9babf06e9bda18b028acceae3078eb0d1af05f6d4c3e503c79ca8d1069bc7f48903ec8fd8f506e5aed4d104b5f6b9bd078aa284f504dae9e9e1018fc6f4c90693aadb9501b4baa4ed06b89e8bb901fea185b5078284ec8102a394b5d907a6f89ca5068f9c8edb03dfe3f3c706b48fbeff0484d7a3eb06fdf69fc704cebe84b307a2e9cfeb04f3b1b4d703dbd5a78d01ac9d8bf90480c8d7b101d190bc9d39b4aed305bd98959f04a5bc87d54f0fa0b42ddb0302038d000601e70115adb6fc8112d4fe9fe50da48ce7ad0acbd48b9116b7f3f7f513dfbb9bd90eaec9e3a10bd69187850aa9f4d8f707d1bbfcdb02a0cac4a318eecda1f70bb4b1d4eb08dbf8f8cf03ab87c09752cee3fb0dc9abccd30af0f2f0b705c081b7ff02e7c8dbe30ed3e8c8c70bfbafecab06cabeb3f303f285d7d702c5e9a9c91993ec879d13e2facee5118ac1f2c903d0a6a5bd77edc9a114edb7cad91294feeebd10e8e2c0af0e90a9e49308dfb8abdb0686ffcfbf04dae3a1b10282aac595568e97872760ec0aa001c500065a014bd1c29104bdd7c1f506b6dac1e7030eb0852cd91400085b01029dd29cf748a28fe70a8dcbcfc908b89bc2b905f893aee103edb79ead02e889969301fdb18fcb788387b1288182bb0dab80e90b59850a970302008903030296fdfeab0594eac9b706d3e0eefd030d9bed2cb003030089000000000afde9cdf9c50eb287daf1b905a7bedd808108dbdce9f7f509edee92ee990da28c9fe68d0497c3a1f4d507cbe1aeecc909a5f0b5a8c30cda8ec2a0b703cfc5c4aeff0783e3d1a6f30895f4fa9d970bca9387958b02bfca89a3d305f3e8969bc705f5fe8486bf09aa9c90feb31fd3938cfb03d3f1a084ef04e682c8fb93089aa0d5f3870f82dcefe2ef02c3f5e4f9c3049e84ebb5bd07d2a2f8adb10ebadf929d9901fbf887b3ed038e89b0aa9106c2a7bda2850daae3d791ed6bfccca8c102c68bd2e4bb05faa9dfdcaf0ce2e5f9cc9723feeee2eb01fe8df59ee505b2ac8296d9078cbb88d2d32751fb09ea02c7000603e701030307001cb6f6eadca104b9f9b7ccbd06dedbe99dd52180bbcdfed10dcd82fe919d27eee2e2f2992a93c594c3b11296c7e1b3cd2297f8bcebf50a9afb89dc910cbfddbbada926e1bda08ea513ae84d0a0f12dcfe4b581ed2ff4c6e6d38517f7c9b3c3a10bf98ad9fbaf269aeabedcab28bfccf0adc310c2cfbd9ddf2fadf485a18b17b0f6d291a719d5d983e2bf01d8dbd0d2db11da8cac8b832bfbec90ebff2ea0cec2bd9716a3d18fadb302f098bfbfff1d91f8a4a0fb1fb6dad5f29307b9dda2e2af1d9c8fd0aaab059f929d9ac707c3f4ceebdf21e5d4b3ccdb0eb29be3dfa728d3fbc8c0a32af8ddfa91bb12fbe0c781d722fd91a2b9ff0b8093efaa9b0da4f6a0fbb327c6d685dcaf14939db5eefb2eb4fd9acff730d9dfcca18f18dce29991ab0cdea3bfc9b9278083a4aab529a4e5d5fbcd11a7e8a2ebe930938ceaef9518968fb7dfb11abaf1e9b0c902bdf4b6a0e512bfa591d98d2ce184f6ba892f85e7a88ba11788e9f4fbbd03d5b1a58e891df79189ef85209bf3bbc09d089ef688b0b92ebf94c6d9a716c29793c9c318e6f9c59adb69fc928af71fd5a0da8ea307d8a3a6febf09fd85d8cfd7249ee5bdb0d318a0a6e3e8e123a9b0d8fd02c88be2aa951ce9ebc78b9110ebacedc39f2b8d8cd2a49b1f8ecdf8dca94f488809ca03e1000603e20123f294faf1ff11cdb4ae8fe32196eac8f5eb0ef289fc93cf1be095e4fdc309bbb5989ba71984ebb381af06e08ae69f930bbc97b994cb2daaaea0dcef08e0ed8798b72acf83eee0db03aa98a3a08f2598af8ae8b34eedf1a3fb22bd84d8ec9f33b4908cd0b1218fafbfee9530d8e5dad49d1eb4858df2812ba290f6dbf518fdb0a9f9d928c6e6c4dfe116a285f7fdc51afe92caf2fd08d9b1fe90e118a2e898f6e905fe87cc94cd12ec93b4fec147b2e89ca51090e98382ad31feffeacad11ea58efbe2d50c80aeaf80b91bc9e4c9e6c109a583fd84a516938fe5ee9903eeaf998bfd13b7e5b3f285019384e78fe905ef91ba85a127dda8a1cdc50393e788898d2581fdefd1b131f089d8bba51fcba98bd9892f94dfa6bf911ceffed9dcf52de78a8dc1871bc2a9c0deeb2b8bdfdbc4f318e6ff8ee2d725d58af7cccb13b0aaaaeaaf22f9e0c5d0b710d4fff8ee9b15b18ccbe3d3038cabff81b712d5e299e7bf3181cd85a30d9f8db5ef972f8da49db7bb0ac3e383f3832cb1f9ebbba709968deaf4f92b84a4d2bd9d06bae3b8f8e528a8faa0c18901848ed580bd22f2a5bcc8e132bbdbd7aee92096fb8acccd318e86beb0df1ee9a5f1cec32eb2dc8cb4cb1c8dfbbfd2af2d8586f3b6c11ae0a6a6d4a52bd7b1dab8b74f43df09b30302008900000103008103e6002b0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block10 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],137,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 3436 0xdacb0ad010185cf0c850a000603ea01030301ab96c5c48d038fbe9892b902888bfca39103ecb3cef1bd03c1f6e9e199569cfba3c5049eeca0c09d01b392b282c9039fb5f18fb133dc82d1dd03fcaba7eeb50190d1b9b0e16694d4a0bd02cabca6eee901c38a8affc103a7b1ddcded0499c5c6f58301adebd8b7af26b9bcc887028ae18f96b301e0a4aa868f03c4cbfcd4bb02bd99e0e59304a1c1b3b3bf01bde3b1b4a703a28b8482d3029ad8e893ab03ff80bae1d703d4c3d5d1b368e9e793df04b1b98cb0b701c5df9df2e356a0c7beef02bac89a8d9b01b395fe9df30397bdd0ec9f02ed80ebdbfb01a6fd9ea703c9f6a2baff5e9cb3fdab02cabff38a9304aee7c5d8bf03a7b5a9e9973bdbbbabc3119ed69b9f01f5c6a8e9cb6e948cfaa302d2bbdfc8cf03c4cfc8efe558f5dab29104a1c4ffcee901b5eb919195018baeac80f102efd5fecf9d01e8a3e2dff503cccbb5aea168edb3af8902cd9585fdb501c5e2ea8e8d03aa8abcdcb902ffcdd7cc9513f3e98ec103dcc38eab9970e99fedc501e2fd8994db03c7a4dbe38702bff2bff3df04a49a92c28b03f9ddadb1e7018e83bef49306d1a384eb01eaf8f5d39702dd8cdefaad04c1b4b1c8d903ba8295d9b14ea8a79bdd01c0bc90c2f303a4e3e3919f0496f7ccb8b54f13eae534c00302008903d5000617820109a9e8bb017aee0bfa0900062b01319a9781019cb3e5c505abcecdd703129eaa34901400082c011fa8d2d901718c0bc603030b000509a501caa1c3ff079febc2fb04f182c1c90310e4e832ac030316000807870103030700030301ed01c10a000607810109b08ad1febd71bdafafa915eae2b38d810dac9590bded08e9d2acae892b8589def515a4aa8dbccd0ce5dceaedb907dce1e18da12594d487ba8d1497b9c29be50bd8ec9fccd10796a9bbbced24ce9be1e9d913d1819ccbb10b92b3f9fc9d06f38da8d4d324aaffcf81bf13ade589e3970aef97e7948306acd583849f23e4c7a9b18b12e7ace492e30aa8dfc1c3cf059fe4b7e3b722d7d6de90a311dabc98f1fb099beef6a2e704d9ac92938322919eb8bfef119483f3a1c708d5b6d0d2b301f992d680ff1fb184fcadeb0eb3eab78fc305f59d94c0af01b2dab0b0cb1eeaccd6ddb70dedb291bf8f05aee4eeeffb25e9e58fe31ddddc8bbccf0ce0c1c69ea704a1f4a3cf9325d5f188bbaf1d97a3e5ec9b0c9a89a0cdf303dbbbfdfedf25b2d4f5d3951cf487d384810bf6ed8de5d903b89feb96c524ec9cd082e11cadcfadb3cd0bb0b4e895a502f1e7c5c69123dfac84e1f91ba0dee292e50aa3c49cf4bd01e4f6faa5a92398f3df91c51adaa6bcc2b109dd8bf7a489019ebed4d4f522f5d7cca9ab1ab78aa9da9709b9efe4bbef7ba2c1ecdb22af9fa6d8f719f0d28489e308f3b7beebbb34ea9c9ca7228c8393f0dd19cdb5f1a1c908d09bac83a111ce89b48d21e8e78188c319aa99deb9af158af38d91e54f5dbd0b8503d9000605970101e001bf008201dcefd3a702d5ac85eb04c6a4eaf305bee19db702e5f398ab03deafcaef05cfa8aff706c7e4e2bb04f7faa2b305f0b6d4f72e93b89f01a6cfeae30680fde7b706f9ba99fb01b796fda302afd3afe702ebf1c98903e4adfbcd05d5a6e0d506cde3939903f4f58e8d04edb1c0d106deaaa5d923cad6bd0686fc989506ffb8cad901bd95ae8102b5d1e0c5078fffdd9955a08dfd02c698f38503bed5a5c90589f5b4cd0682b1e791408ecab901b8cafcfd0692f8f9d1078bb5ac9501c9928fbd02c1cec28171e481f901eaa0b4bd03db9999c504d3d5cc8901fae7c6fd02f3a3f9c104e49cdec905dcd9918d0698f7aaaf0791b3dcf301cf90c09b02c7ccf2df07a1faefb3679ba09702d894859f03d0d0b7e30280e5f7db02f9a2aa9f04ea9b8fa705e2d7c1eb0389e9bcdf0482a5efa305f39ed4ab06ebdb86ef07a7f9a0916d99d0f502de92b5fd03d6cee8c17de0e3b501f69d95f903e795fb8104dfd2adc5059bf0c6e70694acf9ab5289dcd301cac68f970286e4a8b902ffa0dafd03bbbef49f4f0df0883091038e000a05900101c901ba00820303070002909a9180e70bfbb3e8f4e304e891d2b0db019ec0c78ed70a9880d590c306ceafc9eebf0ceff896c0b709a6a78b9eb307c1bec5cdb103f7edbaabad0a99b686fda506cfe4fbdba10294baa6c78d0bffd3febb8904ecb1e7f78101a2e0dcd4fd04ef9ccbd0c501a5cbc0aec107c7948d80b903fdc381deb50cf7838fe0a109adb284be9d029a8fedfa950c85a9c5ee910aa0c1809d8f06d6eff4fb8b0cf8b8c1cd8309aee7b6aaff04f3bce196eb01a9ebd5f4e707cbb4a2c6df0481e397a4db029cfad1d3d90c8894a9c7d504f4f29383cd01aba187e1c90cfba3a5a6c709b1d29a84c307cce9d4b3c12752950a01f80005038d010303048898f3a906c9e1c9e50499d6f4fd06db9fcbb904bcd2f8a506fe9bcee104ce90f9f9078fd9d0b505a5c7829d33f3d6f905b78583f145b1d8cd05da81879968addbf505ebbf88ed79ebddc9029ad088e704dc98dfa302ac8e8abb04edd6e0f702cf8a8de30590d2e49f02e0c88fb705a290e5f303b7fe97db05f9c6ee9703c9bc99af068b84efeb03ecb89cd706ae80f39303fdf69eab06bfbef4e705f2dab5c30181878a9f068498b7970192c58bf306a794babf01b5c18f9b06b8d2bc9301c6ff90ef079088c4b7029eb5999307a1c6c68b02aff39ae711a6c7d302d2ef9e8f22e4c9a702e4ad9fe3048591cb8106c6daa1bd0496cfccd506d898a39104b9cbcffd06fb94a6b904cb89d1d1078cd2a88d05a2bfd9f530ecaed105b3fddbc942aab0a505d6f9def165a6b3cd05e8b7e0c576e4b5a10297c8e0bf04d991b6fb02a986e29304eacfb8cf02cc82e5bb058dcbbbf702ddc0e78f059f89bdcb06bfede8e901ce9abdc506d1abeabd01dfd8bf990380bceab705c285c0f306e2e9ec914f0c999c2edc0389000652010606a40143b9bf8fdb02e9f9c9af8b03ab9df9fd8505d1de849cb50389efb295bd02f9988ea1d905f1d3ed82e70183a590dcbf03fbe0efbdcd03a9e59afbef058f80f4cda50b49cd0abd46000601f2010a9985cbeaa50cb596a0b3d90286ffc686c104a3909acff549abbdfef902e5bc92c8ad079dddbbdb9509b9ee90a4c90394dab8e9a305b0eb8db2d709e98cb6c5bf0c859d8b8ef308abb8aebdf70ac7c98387ab19b2a8da9302b5c2fda3c703f2bc96a79f068ecceaf0d30ac6ee9483bb0ce2fee8ccef09899a8bfbf30ba5aae0c5a7779486988f0393a4dae1c30bd4c986e69d0df0d9dbafd103c2c38182b905ded3d5cbed0284eef8faf104a0ffcdc4a508d9a0f6d78d0af5b1cba0c104d09df3e59b06ecaec8aecf0ba4cff1c1b70dc0e0c68aeb079bcceecfc509b7ddc398f90392c9ebddd32745830a9901ec000603e20121f7eba2e3970690bcf0dedb289ee3e1f1e30cb7b5afeda707fe92f5c0fb1985a6ae8abf0ea58bb4cfc71fac9eed998b79a485cac31280b7be948707a09cc4d98f18a7affda2d313ee8dc2f6a724f5a0fbbfeb1a95868284f32b9c99baceb71da8c2a1cc9901c193efc7dd23cfbae0dae507e88caed6a903aee9f4a9fd14b5fdacf3c109d5e2b3b8c91adcf5ec828d2998bcef81c50db18ebcfd8902d0f3c3c29113d886fc8bd50f9ee4c1dfa920a5f7faa8ed15c5dd80edf526ccf0b9b7b91489f09f9e9d259183d7e7e11ab0e8deace92bb7fc96f6ad26fed9dcca810b97abaac5c53790b18acd11bea3e9d4911ff9eaecd3c90492bcbacf8d26a0e3abe2950ab9b4f9ddd9068092bfb1ad1787a5f7faf10ca78afebff91dae9eb789bd0fbac79e879f20c1dad6d0e315e1bfdd95eb26e8d395dfaf22afb0dbb38306c882a9aec728d6a99ac1cf0ceefae8bd931baac1ebbccb2cb1d5a4868f21d1baaacb9705ea8bf8c6db01b0e9be9aaf12b7fcf6e3f307d7e1fda8fb18def5b5f2bf0aeb9e9cf0a11bf2b1d5b9e5119296dbfeed2299aa94c8b11de087da9c8501f8d9a897c924878099aad1089fd1e7a695279abcb8f1f70bb38e86edbb52f38db2c311da86c5fc8703e6afacf9e914edc2e5c3ad06f9ebccc18f4f42f60a9303dc000603e6010303070017c886d8ccf116cff7b5a78d14dfd8eedbc513e7c9cbb5e10f8efd9af8ed0e96edf7d3890ca6cfb187c10baec08de1dd2cbcf9aac8e52bc4ea87a38129d4cbc0d7b928dcbc9db1d52483efecf4e1238be0c9cefd219bc28383b520a3b2dfddd11fe7ab8e8adf1eef9beae4fb1cfefda499b31c86ee80f3cf17aea1d0b6db16b692ad90f714c5f3e6c5af13cde4c39fcb06bc8ed58ed305c3ffb1e8ef03d3e0eb9da702dbd1c7f7c32ca394a2b2cf2bab84ff8ceb29bae6b8c1a328c2d7959bbf0285e4ee8ebb018dd5cae8d72dbdc68f958f2cc5b6ebefab27eceabbb2b726f4db988cd32584bcd1c18b248cadae9ba716fad7c08aaf1682c89ce4cb1492a9d69983139a9ab2f39f0ec1ce82b6ab0dc9bedf90c70bd9a098c4ff0ae190f59f9b0aa589a3cca909acfa80a6c507bcdbb9dafd06c4cc96b59901ebffe5f8a573f0c2d2c12da3e186fef92cabd1e3d9951f99fbf5c89d1ea1ecd2a2b91cb1ce8bd6f11bb9bee8b18d16e0f2b7f49915e8e394ceb513f8c4ce82ed1380b5aadd8912c4add98a9711cc9eb5e4b30fdbffef98eb0ee3f0cbf3870a8ba49bb693099394f890af07a2f6b1c4e706aae78e9f8305eedfbccc9104f6d099a6ad0386b1d2dae5028ea2afb58101d29adde28f5a8bbabcab1e83e8e9b94f3ccc09ff0302008900000105008103ea002b0101000100
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block11 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block10 (.nil))
      21 3683 0x3031fbc03b30082030307000fb8fba68d22e5e3f18521b8a2efa10cddf9a2c51dafdfe9f508d5b69d9907a7f59bb51ad4dde6ad119696d9f124c2ffa4e92395bea3850ebb94d6a91f8cfb9dd90ab2d1d0fd098590cf991cb1f99a911284e4b3e325b1ccfedb24848bfcf70fa9e2b09b1ffbc8f7cb0ba19faaef09f3dea98b1da0c6f48313e1ffe7c7278ee8b2bf25e1a7b0db1186fde3ff21d8e4abaf0cfebaded30bd0f9dcef1efde2a7e7179cb6cf8f02c28d82b30194cc80cf14c1b4cbc725939b92f710b8f1c69b0f8bb0c4b722b8998faf18f9d282f3049fa8b69702f1e7b4b3169ecfffab26f0b6c6db12968cf9ff10e8cbf89b2495b4c39319e89fdce5058df6908903e0b58ea5178d9dd99d27df84a0cd1384dad3f111d799d28d2584829d851bc5bb90c906eb91c3ed05bdd0c28918eab98d8101b58dbcdd14e1f687d513b4b585f126e19dd0e91cb488eabb07d9df9ddf06ac9e9bfb19d986e6f302a3db96cf15d0c3e1c714a382dfe327cfebaadb1da2d6c4ad08c8acf7d1079aebf5ed1ac7d4c0e5109abfdab723c7a8a5af199a93bf814f3ef606f3039c0008088f0101a3d9b796b76b979fa3a701d590f6d3a9019ccedee099029785cba4c102b7fff5cd8d02c8bd8ae1b35d81eeb6eb6dbf83cb9124bfd6c3db02a0b88882c90b63df0ea84300080ba901029ba2cb95058bdc94c103b9b3a5b906a9eceee505f5d4da8101b2f2a1cd0793e5b4a502d182fbf105f79cf5f901b4babdc50795add09d02d2cb97e9029eb38385058eecccb103bcc3dda906acfda6d5048bcc8abb06fc85d3e705a9dce4df66faacab32e297c703a39be0f301d0f2f1eb04c1acbb9734aab3bf03a4e3fceb01d2bb8de304c2f4d78f048edcc2ab06ff968bd705aced9ccf6a8ae49b398387a703a9bcd0d301d793e1cb04c7cdaaf70493b596930783eedfbf05b1c5f0b76ee3b8830494fdb28b0785b6fbb705b38e8caf70abd3fb3c93bf9703accd88c301daa499bb04cadde2e702a9acc6cd0599e68ff903c7bda0f106b7f6ea9d0683ded5b901c0fc9d8507a1efafdd02df8cf7a90685a6f1b101c2c4b8fd07a3b7cbd502e0d593a102acbcfebd059cf6c7e903cacdd8e106bb87a28d0499d685f3078a8fcf9f05b7e6e0977584a7e340ec92ff03b1a5dcab01defceda304cfb6b6cf02ae859ab5059ebee3e103cc95f4d906bccfbe85049b9ea1eb078bd7eb9704eaa6cefd4f18e6cf3eb30387000a0bf7010cb8ee80f6effd0680a19b82e1e90bddd6beddfec105a589d8e9f0ad0aa7a7baac9bc903eedad4b88db509cc8ff893aa8d0393c3929f9bf906849aad96f2e1129a9cb6e69dcd05a982eafe81a511bf84f4cdac9103f2d3e6cc9ead1088d5f09bc9990397bca4b3acf10fadbeae82d7dd02e9f0c3a6f4930efff2ccf69eff028ed9818e82d70ea4db8addadc358a9fcdc9fdf0ceeac86abcacb12cbe1aa86e7a30c9394c492d98f0f83ebdf8aaff708cb9ef996a1e30ea8d49cf1bebb07f087b6fdb0a70cf2a598bfdbc306b9d8b2cbcdaf0c978dd6a6ea8705dec0f0b2dbf3029ac4b7cab5bf0eb0c6c199e0ab01bfacf5b1c4830dd5aeff80eeef08fdf0ffe18b0c9efffacf8bf711fcb59eaaa8cf0bc3e8b8b69abb0eb4bfd3adf1a307fbf2edb9e38f0dd9a89194ffe707a0dbaba0f1d30ca2f98ce39cef05eaaca6ef8edb0bc7e1cacaabb3058f94e4d69d9f0b9a95e9bdf2d504e1c983c9e4c10abefea7a581990486b1c1b0f3850988cfa2f39ea102d082bcff908d08adb7e0daace501f4eafae69ed104e5c295ddf5b910fbc49fada0a5048aaad3c583fd10a0acdd94aee902d3fbcf93a1850ee9fdd8e2cbf101f8e48cfaafc90e8ee696c9dab501cb98abedf6eb0de19ab5bda1d77080e9d585af0d8682f3a4b09b1288a0d4e6dbb70bcfd3eef2cda311ad8992cde9fb0af4bcacd9dbe710ffbdb1c1b19d0ac6f0cbcda38910a4a5efa8bfe109ebd989b4b1cd0ff6da8e9c878309be8da8a7f8ef0fc98ead8fcea54f2e81068a04ab0008089c011489abd392911295e2cea7ad0eaed0c4d1e50cbb87bfe78102f99aa7d18d0185d1a2e6a915a4fa9ee8e113b1b199fdfd10e5eddbff850ef2a4d794a10b8b92cdbed90997c9c8d3f517dc97b6968115e8ceb1ab9d1281bca7d5d5108df3a2eaf10390f19dc9bf019da898dedb15bcd194e19313c9888ff6af0a879af7e0bb0893d1f2f5d704acbfe9a08f02b8f6e4b5ab17f3eeac8eb31680a5a7a3cf1299939dce8710a5ca98e3a306e3dd80cdaf04f093fbe2cb018981f28d83179bf3f2fa9f11acf2bde89b0fb9a9b8fdb70bd297afa7ef09deceaabd8b1ce192a79716afd39394b312c8c189beeb10d4f884d4870e89b4c6d58f0c95ebc1eaab08aed9b894e306bb90b3a9ff14ffdea0ec8b138c959c81a70fa58392abdf0db1ba8dc0fb34b8889fc916c7aa898ce512e097ffb79d10eccefaccb907aae1e2b6c505b798ddcbe101d086d3f69917e2f8d4e3b51597b596e4bd13a3ec91f9d90fbcda88a4910dc99183b9ad0487a3eba3b90293dae6b8d516b383e2bb8d14bfbaddd0a907c2b8d8aef705ceefd3c49301e7ddc9eecb17facfcadbe70eb8e2b2c5f30cc599addb8f08de87a485c706eabe9f9ae311f3f79fd1b11080ae9ae6cd0c999c9191850aa5d38ca6a115af8c8cdcef13bbc387f28b06bec182d0d94f6cea0df203dd0008089b012b9302a20082030303fda8d2b8c319c7be9fd701f2889885ff02dea8c4f99302abc8e4acf70397e991a08b20a8a9fab3018cc8d6edc703d88ac9a1df04c4aaf694f301ccea8eef9b02b98abbe2af0286aadb969302f2cb8889a704cb8be1efcf67aacdd6e3019dbae490ad0289db9183c103e29beae9e904cebc97dcfd049bdcb790e137fba2f7f50290bbfcde9d02fcdca9d1b1789cdaf9c901e4bd87ecdd03bcfde1d38504a99e8ec69903f6beadf9fd12dd99e19101eb9df3c7b902d7bea0bacd2de0c8cc81019a80f5bf9502f2c1cfa5bd03dee1fc98d103ac829bccb50498a2c8bfc901a0e1e199f1028d828e8d8508c2bfb59d74e2eca8b102cda3c68ed903b9c3f381ed0386e492b5d103f384bfa8e57bc3d8838d01e7e484f6a1029df49bafeb038a94c8a2ff12d3e0fda77ef48df0bb4c94ada49f01b8b4da97b30390f5b3fddb03fd95e0f0ef01f8d692998702e4f6bf8c9b04bdb798f2c359d684d9d726f6a48dbb019396d180cf02ebd7aae6f703d7f7d7da8b048e87ee93d52aa6d9fae90282e7b3e19102ef87e0d4a502bca880888903a8c8acfb9d3187c5d5c5019da7f2c8d901d3b88982a302bfd8b5f5b70498998fdbdf34b7fbc2f36ac891fcbd01d6e8beefd1028cf8d5a99b4f18ce9a3cc7030203d7000a09fd0101e7e9f099869d40aaa49cdfed01cc8fc8dfda8324cffce3b3d301a79794939f8b0194daf9ed81cf018bbcecd9f2f137dd86dbdfd92ebef9c8d0fb028e848489dea902d8c5dcf4e2e30b26de05df4e000808bb0116f3f7c8b9d314c1dde6fca70fddaaa481cf0dab90c2c4a301b08fdb91c718b5fe9fd69b13d1cadcdbc3119fb0fb9e970998d0ccc5af06e6b6eb8883028283a88dab1987f1ecd1ff0d8cf1859fa30adad7a3e1f705f6a3e0e79f03c489ffa9f302aafd8ecb9d19b0ebd38ff114ccb8909599129a9eaed7ed069f9dc7a59103ed83e5e7e518c0d8c8ef8d168ebee7b1e10e87deb8d8f90bd5c4d79bcd06f19194a0f504bef7b2e3c911fbfef1b2ed0fc9e58ff5c10ae5b1ccfae908b397ebbdbd0c8998e6f2b109d6ff85b58504f2cbc2baad02c0b1e0fd810ffdb99fcca50dcb9fbe8ef908e6ebfb94a106b4d299d6f517e5fa91808d15b3e0afc2e110cfacecc8890e9d938b8add02a292a3d88119a880e89cd514c3cda5a1fd1291b3c3e4d110f8a6d385fb0ec68cf1c8cf09e1d9aecdf707afbfcd90cb14ecc78bdfef12baadaaa2c30dd5f9e7a7eb0ba3e085eabf039cffd791d76ae5f5d4ab15bebad8dbd3138ca0f79ea70791a08febcb04df86aeae9f19b2db91b5c71780c1aff89b15e7b4bf99c513b59adddc990ed0e79ae1c10c9ecdb9a49523ccd1f1b917a9bb96b68d12c587d3bbb51092edf1fe890ef9e1819fb30cc7c79fe28707e393dce7af05b0f9fbaa830497ed8acbad01e5d3a98e814cc6b8afab4f6ed10dc0030203de000604f0012cac028e008205fed2b1b704d79983b30483bcacb10319a5c53aee1b000a059c0140f3beb2ac950fa2daf188aca115c389a4a3e7b90d81d0a4e9a2c51180f48be5d48108bfbb8cab8f8d0edfe9bfc6caa5069eb0c08c85b103bab4c2ab99d9129c9bf58199e50199a9f68c8ffd0ffb91a8e2908913fab58fdec1c50bb8fc90a3fcd111d9aac3bfb7e90997f1c484f2f510c8e59daff2fb0887ac9df5ae870ea7dad190e99f05e6a1d1d6a4ab09e5c5b8d2d5e701a48cb99890f307c4baecb3cc8b16a6a29f89cc9713c2a6a1a8e0bf0b80eda1ee9bcb11a19bd589d6e308dfe2d5cf91ef0cdf86bccbc3ab049dcdbd90feb70abdfbf0acb9cf01fcc2f0f1f4db029287f789f6c710f3efa9dff6d317949ddcfbb1eb0ed2e4ddc0ecf712d288c4bd9eb30a90cfc582d9bf10b0fdf89e94d707efc4f8e3cfe3058bc8fb82e48b13edb0add8e49702eabeaee3daaf11cca5e1b9dabb15cbc9c8b68bf70d8a90c8fbc78313aabefc97829b0ae985fcdcbda71299f9d687bdad09d8c0d6ccf8b90ff8ef89e8b3d107b7b68aadeedd0bb6d9f1aaa09902f5a0f1efdba50995cfa58b96bd5496a5d0d1c91593bada80aaf10cd281dac5e5fd12f2b08de1a1950ab0f78ea6dca10eb09af5a38ddd05eee1f5e8c8e90c8f90a984848103cdd7a9c9bf8d0afecb82f4bf9302bd9283b9fa9f08ddc0b6d5b5b71c87b79af0c3049bab9e97a1ff12fd92d0eda28b01faa0d1f898a310dc8884ce98af69dbabe8d3b50fcbc2debed3c115ebf191da8ed90daab8929fc9e514dbabebcac9eb0c99f2ec9084f713cae6c5bb84fd4f1de805b803020089030307004f83b9d72dc9989345e785b1037af50cc104c300062201030307a001e5008262cdacb502b8f2a5e903a484e2c30316d9f936c41c00082d010ffdc2df01018de30ca803030089030301af90e0f905efd2869d04b6a4d7ff031585eb35d9030300892900290101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block12 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩],75,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block1 (.cons rankNinePacked7V6component_49Block0 (.cons rankNinePacked7V6component_49Block5 (.nil))))
      25 1706 0x30303030605000708aa010303050002d8a297a7a302bec7a9bef30fd5ea8dfd04a6defaf0e5048096d6949d03e0858cf1e101b7caa8faf701aadcf286df03b3868cdb8d019182849eaf03a698d5e6f50b22f005a602e74c000603e50101cdfed7ca850ff0caa6c8910beffae1a8891a92c6b0a69520b3f2f4e4910e90d7e0c5fd0a90889ba5f518b2d3eaa4811cf48de8dfe90ad0f2d4c1d506d0a38fa1cd14f2eede9fd91b949ba2ddd508f1808ebfc104f0b0c99fb91392fc989dc51aa4a1ffdccb088186ebbeb70480b7a69eaf12a382f59cbb18c4afb9dab706a194a5bca302a0c4e09c9b10c390af9aa71584caadd68f02e1af99b7fb1fa6c6b7b4930d83aba395ff13a4d7e7d3fb0181bcd3b5e71dc6d3f1b1ff0ba3b8dd93eb0ac59b89c99718e7e6d8c7a314e79793a79b02c3fbff898708e5a8c3c7831787f492c58f1387a4cda5876489b986f305a5c3b7c2db13c88f86c0e70fc7bfc1a0df1dea8b909eeb03c5d0f1c0c711e89cc0bed30de7ccfb9ecb1c8a98ca9cd702d5d7cebfbd10f8a39dbdc90cf7d3d89dc11b9a9fa79bcd75e588bda90f98b0d7bbb50b97e1929bad19baace199b91dfbe6dfd5a10bd8cbcbb78d07d7fc86978515fac7d595911c9bf499d38d09f8d985b4f905f889c094f1149ad58f92fd1babfaf6d2830988dfe2b3ef0588909d93e713aadbec91f319cc88b0cfef07a8ed9cb1db03a89dd791d311cae9a68fdf18dc8f8dcee506b8f3f9b0d102b8a4b490c910daf0838ed517ec95eacddb05c8fad6afc70cdaa0bdeecd4f1da604ff02e003df000604c20115be91c890970c919afffab31bedbfbff98312c0c8f7e39f069689dfa0c31f9fa4e7b4f70cc5b7d789af0398c18ef3cb09fc8bddebb34f9595d5cf10abb9d5d49f06fec38dbebb1d8a95c5a5f713dd9efd90930183b1ece4cb1a8cccf4f8ff049b88e8d9811da4a3f0edb50acab6e0c1ed019dc098ac8917a992d093c50dfc9c87fde11dd8c0c7fcb114abc9ffe6cd1b8f94cedeb511e29e86c8d121bec2c6c7a11891cbfeb1bd0be78ce5eee102ba969dd8fd1296baddd7cd08e9c495c1e9048b88fa94ed1d94a482a9a10abab6f1fdd9018dc0a9e7f5179992e1cfb10dec9c99b9cd1dc8c0d9b89d149bca91a2b91aff94e09aa111d29e9884bd21aec2d8838d1881cc8feda90bd78cf7aacd02aa96af94e91286baef93b908d9c4a6fdd5159e91eb87ef0bf19ba2f28b1bcdbfe2f0db12a0c99adaf705f68a82989b1effa58aaccf0ca5b7fa818702f8c1b1eba309dc8c80e38b2f95b8cda7108bb9f8cbf706dec3b0b6931cea95e89dcf13bd9fa087eb63b28fdca319eccd97f0d703fb898bd0d91d84a493e58d0aaab783b9c57dc0bba3e1178992f38b9d0ddc9caaf5b91db8c0eaf489148bcaa2dea520d097e6e8bf17a3a19ed2db04c9b48ea7931dd2cf96bbc707e18b8a9bc920eaa692affd0af8e2868fff4f16c004dc02d903dd001005900106039d01050010dfadae9b02aacabedbdb02ecf186f7b50586dc98a4f502dca096b8dd02d3f7de99b105b8b1f081f7748adce89f03d8c4eed0e5038df5ee95df04e5bab7a7c50b19c804cf02ca4900065801060002a5f2faa2ab9d02b9e6fdffe5ad54dda2e4b3c368d1a6c1edd303cf93d4dfcb8b02c3dac58bd0cf01fdfdfda1d3b104d0cca7e1f6d9048aefdff7f9bb04e4c0abbfb0e901cc95b99590a30b16ae04ae0302008903030700030303b801b4008203c7bee30be3ad971c9b89ff24b6f8b34dc2a0b704ba88e714f1e5cf1d8dd483219bcb9d29b7b9d139ef96b9428b84ed19f2a6ed228e95a132c5f2893ae1e0bd0b9fde8d13bbccc123f3a9a92c8f97dd03f6b9dd0c92a8911cca84f924e5f3ad28f3eac7318fd8fb41c7b5e349e3a49721cac69729e6b4cb3a9e91b342b9ffe746c7f7814ee3e5b50df7bc991693aacd1aa1a1e722bd909b26cb87b527779f0aa103020089028700054301ca0191008228c3bbc945a4d6d95eb9deb77b9af9c701a6ace29f178c9cf32988fded37b9cbb549b6acaf549ae6c557e6f9f70b11d9d72cdc38000a019301019f018d00820303070005cca0cdeea903f5a3fba3b903add4d1a9f701d6d7fedf8702e693fc8edf0694aacae19347c7ffcaad03ae80cfc4f505858bf6ee8f01d783fcfa8547d6d4a8d70b58a409c00302008948f0ea8b418e949b23f4c8951c91f2a56a8af58d018d968bc9458ed397019aeaabef52e2f3bd019387d5ff01a8becc950b0d8daf29b70189000654010604010303000005e8c0d2ebe50389f2f4b8b5578ef1ebbb05f3ddacd68b01e5e8df898306aae3e2a6e704cfd397a6d903a0aca88d8101c59bdd8cf341dec9d9d115f4edf39b0b46f5098a030200894c002f0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block13 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩],73,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block12 (.cons rankNinePacked7V6component_49Block11 (.cons rankNinePacked7V6component_49Block9 (.cons rankNinePacked7V6component_49Block8 (.nil)))))
      19 773 0x303030306000f9594d3ebeb01e1a6d98fdf15a1ebe784d707edfdeca8cb0aa789cbdfe71487ac92daa310b3e0def8d302fff2e49cc74af3bbc7df0aab9682c29b06d7cacee0cb10b7ed95db8712f0f8f592a305bd8afab69701e9bfc6d4c70bc9e28dcf8304efeb90a0fd0ed08dd79bb90afcc2a3b9e914dce4eab4a501e08894f909e282cf8fb5068eb79bade50feed9e2a8a10db9dab9d3b905ecbef7ad13c6b1cceca50692c3d2909908cbcfb1c7b512abf1f8c1f10ed8a6c4e0a101a4b8ca849507b9a8cae1e91199cb91dca50dc5ffddfad51291e39ec902cb9dc2d5e50cabc089d0a108d7f4d5eed112b8979ce98d108397f494a502cfa9f9b899168fef87ad9108dc818cd1850b958cec88a114f5afb382dd11a1e3ffa18d03edf684c58114a88fc8edc306f4a1ce91b703a0d69aafe70d80f8e1aaa30fba84c0e1bf028696c685b315c6dbd3faab0892edd99e9f05ddeeb0c9b70fbe90f7c3f30beac5c3e2a315cae88adcdf6fe3a8bdb30ad085efb7ef06fcbabbd69f10dcdd82d0db0a82e685a2d513e388cc9d91108fbd98bbc102dbcf9ddfb50594dafd96d10ef4fdc4918d0ba1b290afbd1581d4d7a9f90ea7ddd9fbf373efdf9fe714b4b4ed94df0780c6f2b8d326cff58acd0a86f2bc858903acfbbed7834f319b069d038b03e0000657010600078d95dbeee301be888fd8f69302de93dab6accd749487a4b3cd0386ccbe9ffed501caabc9cda7c102bcd8b5ebbc8f039895f2e9ffe769c891f9948501ae969fd886e701c585cef7d7dd0b25bc05be51000a019601118cb6e922b281cd2b84e6ff030187840cc412000a01960106cde8ac9301e396b79f0387bbbdd5031bf4da36d315000a01960102de8bb68892c301ec81bee58ba302b7cadc8e9edd01c5c0e4eb97bd02849f8eebd9d501eac9a89ab79101dddeb4f1e5ef038ec6d695afa70381dbe2ecde85029cbcdef2a8875ee9caa68dad0b1fc60597030200890303070003030af8c8bb04d89f8701c88aad030188e30c976d00081f01030304fa92c7f90188bae7dd02e99cf8bf0318fce4358f030300891b00210101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block14 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],139,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 1237 0x50101036abdde8ef91dccfd878965ead5d0a718f9f4c8b75fd19fd28f5cc4c4d3835afe9793bd72c5faec8570ffcdacbf25d599e4950cc788cc870b0bb5c229c20302008942000a01bb01078cdb8fa5cb06838b9fcfbb26b3e69ad506f0b39cba8501b893e1fe8d028183dfefe902a5bbdee8d705cabbb9f8af05eef3b8f19d04c0ebcaa29f01c0a3ee8bb50b43d009a346000708d201879a85a8f501c69e82c5c507f8809fa0ab3e9b9dcffb019ce199baf305e7fad5b59714deb4c5a934a0b393d102d9ed9190e373a4b0b0a102f9af8fdf8b0b3fca098d42000a048b01030300000108008108001401010603e9010ce9dcafe3c11093e1bc92a503d6e5b68a8d0780eac2b8f104c1fde1bd8507ec82edebe90ec08d86c9b111ea9292f8952e8ebaa9e703d893c6d8cb0aac9ddfb6930dd6a2ebe4f70b97b68ae98b0ec1bb9797ef0284bf918fd705aec49dbebb0dd8ff8d81f311838499b0d704c68893a8bf07f08d9fd7a305b1a0bedbb708dba5cb8a9b0fafafe3e7e312d9b4f096c7019db197c89904c7b6a3f6fd0b9bc0bcd4c50ec5c5c983a90c86d8e887bd0fb0ddf4b6a102f3e1eeae89069de6fadced07f2e9c0f49f0b9ceecda38311f0f8e680cb0289f7d3c9cf03defa99e1810788ffa68fe508de81eca797273f8b08fb01ee000601f1010e94af948b9f0885beb080fb0fd5e3a4fcf309c6f2c0f2cf12d8cbc6e09b0cc9dae2d5f72bf99ac1af0e8b8ef3c7cb0b83d6c1c2b904f4e5ddb8950cc58ad2b48d06b699eea9e90fc7f2f497b509b982908d911189a78589890afab6a0fee504e2a59cb0ed12c1baf5b78906a3d9ada2c114e8c9989d09a6c1cf85e90397d0eafbc50ae7f5dff7bd04d984fbed9901d1ccc9e8870fb0e2a2eea3039380dad9db10f296b3dff70695e8fcbd8306f898b2df07d79d8daed701c8aca9a4b312aefab4afe10ca089d0a5bd02a88890f50de1bde197910ada85af91ff04cb94cb87db01c3dc9982c9273ba708e501eb000603fe0103030703001303fa01030306003390b9ed92f3288cc2b6f5871284d3cab9af0780dc949bc30ecdf7d5c9e703ca809fabfb2ca38283b3e3219f8acd95f704a9e3f6fb8f3886dd91a0e321feeea4e58b16faf6eec79f1ec892aff5c313c49af9d7d73c9d9cdddfbf3199a5a7c1d30ca6f1a490fd01a2f9edf39129fbfbd1faf91ef8849bdd8d26c59fdd8bb11bc1a8a6edc505b9b9bab1ed3996b2d4d7c11ca18bfebcd9119d94c89eed39f696aca6d52ef29ef688e936bfbab7b78d2bbbc38199a115b3d494ddc90aafdcdebfdd3c95c1b394913191c9fcf6a51b89db90bacd1085e3da9ce117d2ff9bcb850ccf87e5ad9935a889c9b5812aa4929397950daeebbcfcad02aaf486dec12b83f5eae6a91ffffeb4c8bd27cd99f5f6e11cc9a2bfd8f506c1b3d39d9d3a9eacedc2f115abf8ea929b0aa881b3f4af33818397fc9727fd8be1deab2fcaa7a38ccf24c6afeceee30ebec180b38b03bac9ca959f25a693c4bdf71aa29c8ea08b049aada1e4b337f7a6bc8a8763d1acf4eb34c0cac79abf1eb8dbdadee713b4e4a4c0fb2da3a0f1d3e5229fa9bbb5f90c97bacefaa10193c398dcb508e0deda8ad93cbdd7f4b0ad26b5e987f4d51bb1f1d1d6e935a0ae9ee9d32a9cb6e8cbe71494c7fc908f0990d0c5f2a322ff8d93858d17fb95dce7a131e9d2a9fa8b4f38a508c80302008900000104008103ec000f0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block15 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 973 0x50390019789eddd03aab7fee901d194a18164c2b28d02def7f0e901f2a681f51982a48d05c5ff9eb90688a2e0a1059bd0f1ad03c2ad93c502d5dba4d104d090e3ad03e3bef4b9028a9b96d1019dc9a7dd03f487e4f30387b5f5ff01ae92989741c0a9a302bbf5e7ff01cfa3f98b068fcf84c305a2fd95cf05e5a0d7b704f8cee8c3039fab8adb02b2d99be704ad8edac303c0bcebcf01e7998de77ac79ef303ae83d39f02c1b1e4ab688e86c306958b80ef01f5f1d6ab01899fe7b705c9caf2ef04dcf983fb059f9cc5e304b2cad6ef02d9a6f98701ecd58a9303e78ac8ef02fab8d9fb01a194fc9334c38d9f038b81cab5029eafdbc1458bfdd905f288f88501d2efcdc1669ddecd05a6c8ea8504b9f6fb9104fc9abcf9048fc8ce8502b6a4f09d01c9d381a903c488c08502d7b6d1917e92f3a911c184b502e7ffc1cb01fbadd2d72289f4ef05cf86ef9b01afedc4d7439bd5e30583c6e19b0496f4f2a753e4c69d0680e1c0c904a7bde2e103baebf3ed0691aab18305a4d8c28f01e1c896854f0ea89b2ccd03020385000a200104c3f4b5f115e4c2950498abb1c7030d94d32ca414000c200103bd8ef2ef01bee1e88b3fcba2d9030c8ee32ae20303008900000000030303030700068cdfc9c6a707fac6d2f9a30bd694e5df9b0dc3fbef929705fdeab18ec307ebd1bac1bf0bc79fcda7b70db586d6dab30eabfa9bb3f11099e1a4e6ed038a9acacaa504f881d3fda10e9d8582fc8d108aec8caf8902fba5b292c104e98cbbc5bd0dff9ad28cc50fed81dbbfc102ddbb81a2f904cba28ad5f50df0a5b9d4e10fde8cc387dd02cec5e8eb9504bcacf29e9105b3a0b6f7cf07a187c0aacb0afcd5d390c30ceabcdcc3bf05a4ab9ebfeb079292a7f2e70aede0bad8df0cdbc7c48bdb0dd2bb88e5990fc0a292989502b0dbb7fbcd049ec2c1aec90595b686888707839d8fbb8307fa90d494c12747e109c70291000601f50109e4ccb7b5d907f7da8be4dd049df5b4c2e502b18388f1e90acdc7f8fffd08e0d5cdaf810586f0f68d890399fecabc8d0b8285d9e58f099593ae949305bbaed6f29b03cebcaba19f0beb819bafb309fe8eefdeb706a4aa98bcbf04b7b7ecebc30dbcf89ec3fb0bd085f2f2ff07f6a19bd1870689aef0808b0ea5f3e08e9f0cb981b4bda308df9cdd9bab06f2aab1caaf0edab1c0f3b10cedbf95a2b50993dabe80bd07a6e892afc10fc3ad82bdd50dd6bad6ecd909fcd5ffcae1088fe3d3f9e50ff7eae3a2e70e8af8b7d1eb0ab193e0aff308c4a1b4def710aca8c487f90ebfb698b6fd04eabcddbcff2743bb09b00302008901f3000608010303000003030700010500810c001f0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_49Block16 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 2398 0x3f4daebd50be48ac6c91bc2e9fcb1079dd387a512b5fafde91aa5aad8dd0defc3bec515def399b90bcca7def313bbd7b9e70785f09fcf0ef59ffac31a8dc7f18705e8b0fbfb15c790b1e301a1f9bcd71afbc1c5af06d6aad0a316b58a868b028ff390ff0da89b87c31597cae2b708e1e3c89f10d193a39306bec7e8cd0eadf7c3c101f890a9a909e7c0849d14ffe7fae15ad185d510b9b0bbbd18a8e096b10e9694dbeb1685c4b6df09cfdd9cc711bf8cf7bb07acc1bcf50f9bf197e90589a5dda32769c50ad001c7000705bc01c49dbbbb03d2a1e7af03eeaabf9703fcaeeb8b04c2c4c6cf04d0c8f2c304ecd1caab04fad5f69f25c3f3d733c89fcb4fd0f7b35dd5a3a701a3eafeeb01b1efaadf01cdf882c701dbfcaebb01e2fec4b501f182f0a9028d8bc891029b8ff48502e1a5cfc902efa9fbbd038bb2d3a50399b6ff9904ddf3e5f104ebf891e5058880e9cd05968595c105dc9af18505ea9f9cf90686a7f4e10694aca0d504ba8fbfc904c893ebbd04e49cc3a504f2a0ef9905b8b6cadd05c6baf6d105e2c3ceb905f0c7faad019bb5f7e501a9baa3d901c5c2fbc101d3c7a7b50299dd82f902a7e1aeed02c3ea86d502d1eeb2c902d8f0c8c302e6f4f4b70382fdcc9f039181f89303d797d3d703e59bffcb0481a4d7b3048fa983a705d3e5e9ff05e1ea95f305fdf2eddb068bf799cf38be8bf346c2b7e762cb8fcf70cfbbc377d1d1bd0185d5fdb101a1ded59901afe3818d01f5f8dcd10283fd88c502a085e0ad02ae8a8ca102b58ca29b02c390ce8f02df99a5f702ed9dd1eb02f49fe7e50382a493d90389a6a9d34f0fd5ab2eaa03020389000601ea010ac7e89cc70284b9cdc30eb68ef7bb05f2e0a8b71692dcada30dcfadde9f1a8183889711bdd4b9930d9bfd91d104d8cec2cd118aa3ecc508c6f59dc118e6f1a2ad10a3c2d3a91cd597fda11491e9ae9d12c4a6fbe50a80f8ace116b2cdd6d90def9f87d556e8c4c115cbecbdbd04c58f9fb519ba9398b11598bbf0ef0cd58da1eb1986e2cbe310c3b3fcdf03aafdb9cb18a081b2c70799a494bf1c8ea88dbb17ecd0e5f90fa9a296f51bdaf7c0ed1397c8f1e90ef5f1caa706b2c2fba30290ebd3e12763bc0ab201c700065f01068ae98f9704b0c3c99303c3b0e691030ee1f62da61500085f0104fdf5e08105d5a280910b888dbe9f0bdfb9deaf06afa0b6c70ab685cadb0cb9b894e506b1f2cced08b5a596f707899eecfd02addfceff0b5bba0aa83c000601e80103fed89bed05a0aea3c105f199a7ab030dc9db2cfc15000801e8011eb0d0a2c305909db6af12cfccce8719afa499f31b8dcfdd8f01ed9cf0fb0faccc88d3168ca3d4bf19bc8fbab51bdccea10ddb8be5f914bae3b1e516998ef5811cf8e6c0ed0ab88ba0c51197e2ecb10fd38dea9916b2e5b68503f28a95dd0ad1e1e1c90cb08da4e5138fe4f0d14f89d0a907aee19c950adecd828b11bea4cdf71efdd3e5cf05dda0f9bb07bbccbcd70e9ba488c31bdad3a09b02baa0b48705ea8c99fd0cc9e3e5e91a8992fdc168e091ad0498cbf7a30af8a3c38f0ea88fa98527549809fb03020089030301d7b6d493059398ef9f03e4a2c895030cbfcf2bb803030089000000000303030307000cf0d7aef2c70da8de97cccb0e98ebe980d30ed0f2d1dad710e994dd9ceb11a19bc5f6ef1291a997aaf712c9b08084fb18da8fb9f1b3199296a2cbb71a82a3f3ffbf1abaaadcd9c31cd2cce89bd71d8ad3d0f5db1dfae1a2a9e31eb2e88b83e7069087acb8e906c88e9592ed07b89be6c6f507f0a2cfa0f90a88c4dae38d0ac0cbc3bd910bb0d994f1990be8dffdcb9d11f9bfb7b7d512b1c6a091d913a1d3f1c5e113d9dada9fe515f1fce5e1f916aa83cebbfd179a919ff08517d29888ca8929ccafcdb5ad2a84b6b68fb12af4c487c3b92baccaf09dbd2dc4ecfbdfd12dfcf3e4b9d52eed81b5eddd2fa5889ec7e104b89fb2c49904f0a69b9e9d05e0b3ecd2a50698bad5aca908b0dce0eebd08e8e3c9c8c109d8f19afcc90a90f883d6cd22ebdfcafbcf23a3e6b3d5d32493f48589db24cbfaede3df26e49cf9a5f3279ca3e1fff7288cb1b3b3ff28c4b89c8e832ed597d5fabb2f8d9ebed4bf2ffdac9088c730b5b2f8e2cb01d08cdeb4df028893c78ee302f8a198c2eb03b0a8819cef1c8b8fc8c1f11cc396b19bf51db3a482cffd1debaaebaa812083ccf6ec9520bbd3dfc69921abe1b0faa121e3e899d4a509c187bb89a709f98ea3e3ab0ae99bf597b30ba1a2ddf1b723fc8aa596b924b4918df0bd0c91b0afa5bf4f4a8209da030200890104008100000b81e5f98df90e8e8892f1f514a6ccc6b9ed17b2eee09de926f099e191d529fcbbfaf5d1309580aebdc935cfb681c52be1ae9ef98d2eedd0b8dd89029ac1da858105a6e3f3e8fd14e48ef4dce917f0b18ec0e51e88f5c288dd219597dbecd909a5bf9fced70cb1e1b9b2d312caa5ecfacb15d6c886dec72593f387d2b328a095a1b6af2eb8d9d4fea731c4fbeee2a32a8587c5b9eb2d91a9df9de73e9b80c5df03cabd9aa9db1387e89b9dc716948ab581c31caccee8c9bb1fb8f182adb705ecf1ecd09308f99486b48f0f91d8b9fc87129dfad3e08321dba5d4d3ef24e7c7eeb7eb2b808ca1ffe32e8caebbe3df26ccba92bba729d8dcac9fa32ff1a0dfe79b11efe7ab970fcf9ae89f8312dbbd8282ff18f481b5caf71c80a3cfaef30490cb9390f1079cedacf4ed0db5b1e0bce510c1d3faa0e11ffefefb94cd238ba194f8c929a3e5c8c0c12cb087e2a4bd24f093b8fc8527fcb5d2e0812e94fa86a7f931a19ca08bf50df2f48edfe110ff96a8c3dd1797dadc8bd51aa3fcf5efd102b4a4b9d1cf05c0c6d3b5cb0bd98b86fdc30ee5ada0e1bf1ea2d8a1d5ab21aefabbb9a727c7beef819f2ad3e188e59b12e488ccc79915f0aae6ab951c88ef99f38d1f9591b3d78907a5b8f7b9870ab1db919d8325add5e79f814f45cb09c309b3000a01f50103cabec281db0ec0c8dae8a731e0dd95bf0ba7eaf5fc8b0bfde3ab8d8704f6afaca3d308e585c6a0eb01ddd1c7b7b70798d6d3eadd11a2d581a903fff8eefec10ef68387e58d0fcbfbbcf68908c4c7be8cd50cb39dd889ed05abe9d9a0b90eb586f7bce107add2f8d3ad0b9ca992d0c50494f593e79104eaedc8f88d0fe0f7e1ded901d28fe48bf10cc899fcf2bd05e0f1d5e30afbeb8abcaf0eeac1a4b9c707e38da5d09308b985dae18f01b1d1dbf7db05a0a7f5f4f31096b28edbbf03d3f983bee50eca839ca5b13b9b9ed2c90bb1a5b7b99510ecaac3ecbb09e4f6c583870f9ffbd1b6ad273d95099f030200890000030307000103008101f900230101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block17 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨109,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 3395 0xdf8d2c7bd0cb0e6c1d109a18eb5f907d9a2b08d1998c1cce117d0d5c6f514c0fdbb9d12f991b5b112959bb2bb10cdafaccf0dbdd7a0f70bf5eb9b8b048ecefdef02c6e2f88318ddc6a69b1795daa0af01a7f1cec71986c182cb15f6e8f6f314aefcf1870cc7e0d3eb0afff4cdff07f09cc2a706a8b0bcbb05c4bab9c503fcceb3d96cf6a88118cbc5dc8510e4a9bee90f9cbdb8fd0c8ce5ada50ac4f9a7b909e183a4c30899979ed70589bf92ff03c1d38d9302dddd8a9d0195f184b131fb81bb2773f20b9b01c600065d0103f3da99ed059bd3d9c105efd0b9ab03119a8230f315000805b70105b08986fb089ff8f98b09b1eab3c501a1d6dab509bcdffd06b5a9c1b9048b9e8cc703949fff08d98cb6ad02f384928f04d182c9e50b6ac70b913a0007089101c4a4e9810380d49fdd05f9b38d95019c93dad102b0b282fd03ece1b9d94bf1bdf10288a0f4cd0488ccb6f505c4fbedd102a48bf1e903e0bba8c504f4d9d0f117ba9ead0390998be504ccc8c2c105aae09def4dc0ebab03c69fd8e30582cf8fbf0696edb7eb01b9ce85a704b2acf2df05eedca9bb01d5b982c30391e8b99f068ac7a6d701ada7f49302c1c69cbf03fdf5d39b5d85d7b30299b58e8f44b9b58b0280e8ebe704f9c7d99f1ca8a6db01b0c6cf8702ecf685e305e5d4f39b0188b5c0d70388e182ff04c590b9db01a4a0bdf302e0cff4cf03f4ee9cfb05b19dd3d70290add7ef03ccdd8ecb04aaf4e9f905e7a4a0d502c6b4a4ed0482e3dbc905978283f539e2d1b103b2c1bee904eef0f5c555cdcecd0291fd85a9058adbf2e12dbcc09d01c1dae8c902fe8a9fa505f6e98cdd0199c9da9901f7e1b5c703b490eca313a0f0bb01cfd0a79702e3eecfc304a09e869f7fae8ab702bbddc1930399f59cc104d6a4d39d01b5b4d7b502f1e48e9103cffbe9bf058caba09b05eac2fbc94f0fe8d630c60385000808e4010adad38ff10ee1838c8516ede384ad1af49380c113d3f9f19517daa9eda904a780e9c108adb0e5d51890cda1e756f4a1eb08e3d49a930cea8496a705c9eb86fb09d09b838f11dcfafbb715e3aaf7cb17bcb8c9c302dfc9c7088fbfc1ef0c95efbe8304f5d6aed708fc86aaeb1188e6a393158f969fa709b2a9dfa90db8d9dbbd15c5b9d3e519cbe9cff912abd0c0cd16b280bce102fed7b8f9078587b58d16e8a3f19f1aeed3edb307bbaae9cb0bc1dae5df1ba4f7a1f103eb9ea1f513cebade8727628b0ae001c6000603b70102e0f7cdc103ebb0bc8501a3e5bed7030ec7e32ef115000a0b8401030307000fb2c9e2fd31c5819e891ef6ba9bb14188f1d6bd3dfe9b8c99099d9cceb54dc28bc4cd18e18d86e944a287e5e10fc189a7fd53e5f89e951f84f9e0b11bfaa3968d3e8cdad1992bbe93cec14dd0cb89cd07e6b0eea329f8e8a9af17aaa1a6d739bcd8e1e336b28297bf01d183d9db45f5f2cff31194f4928f3cd5eef18707f4f0b3a34c99dfa9bb17b8e0ebd714ae8aa1b336c0c1dcbf23f1fad9e74684b294f34fc1b4fddf1ae0b6bffb0891efbda32aa4a6f8af2799d0ae8b49ac87e99736ddc0e6bf01fcc2a8db2dbdbd87d34fcff4c2df3d81adc08708a0af82a30595d8b7ff27a88ff38b14d9c8f0b336ec80abbf47f59c898513949dcba145d6c8c922d88e83d51fcdb7b9b141dfeef4bd2f91a7f1e551a3dfacf125f1a492f94883dbce8535b594cbad54968dc954bcf5bc951fdbf6feb10d8daffbd92f9fe7b6e540a98394ab0bc884d6c74fecf3ccdf1b8bf58efb18819ec4d73a93d5ffe327c58efd8b49d7c6b89703edac9ced25ffe3d7f913b19cd5a135c3d490ad46ccefedf311ebf1b08f22f58d8dd54f569e0abd0392000707c801d101b700820303049af4e3d4c703929de7d48b0180efefd39305a29ad28c9705a0e9c4c3ab049892c8c2ef0286e4d0c1f77e8dd4c1bb0282d1a7e7b379faabe6f70492ce929fbf0389f7969f830388c688d69701ffef8cd5db0598c2f38ea3048febf78de776bfc9f0e90597eaaca9ed0386bcb4a8f501fde5b8a8b901fcb4aadfcd73ddaedf91048cb19597d90383da99979d04889decbd9502ffc6f0bcd96e98f8bbe1058fc3daf4e5058e92cdabf90485bbd1abbd01f48dd9aac56bb6ddaa890581d8d39cad03f981d79bf101e7d3df9af95efce39abd5dcbd5d1d104fef6b88ad502edc8c089dd01e4f1c489a102e9b597af9901e0de9baedd04f9b281e7a503f0db85e6e903efa9f89dfd02e6d2fc9dc155a5849cc904f6cfe6d5cd01dda3b9b8cf54ccbdb89303eda0a3f0db02e4c9a7f09f02e3989aa7b301dac19ea6f704f39584dfbf03eabe88df8304ef81dc84fb03e6aae084bf01d4fce883c74ca5ec838b4af4deba9f04ec9fc0f3a302daf1c8f2ab01d29accf1ef03e2effe8eb102da99828df548eb8a8cfd04ea95ecc68104e8e4defd9503e08de2fcd901cedfeafbe14688eefba502d6dea097e701ce87a497ab04e6db8acff303de848ecfb744d7e1b2b904e682c3ebbd01ccd696cebf4f0ce6cb2dd70302008903dc00060caa010ca8afe9cd8322e2bb93f99723fe90aef9ff0edfda9fced327d18ffffcb712b2d9f0d18b13ceaf8bd1f32a88bab5fe8706f1cdb9ac9f1dabd8e3d8b31ec7adfed99b09a8f7efadef229aadcfdbd30cfbf7c0b0a70e97ccdbb18f24d1d885dda304969ca19bed1ad0a7cbc8811bebfce6c8e906cdc6d79dbd1fbefcb7cba10aa0c6a89ff50bbc9bc3a0dd21f6a6edccf12ab7fbaad2c91599c59ba79d16b59ab6a8850196e4a6fcd91a889a87aabd04e9e3f7ff910685b992fff91cbfc4bdac8d1fcab6ca91810aac80bae5d50bc7d5d5e6bd2281e18092d10f9ad5a6e8f525d4e0d1958926f0b5ec95f111d1ffdceac51a93d499f09d04f59e8ac4f10690f3a5c5d91ccafecff1ed09e3f2f6c891209dfea0f4a521b9d3bbf58d0c9b9dacc9e117b8a381dfeb0299ecf2b4bf03b5c28db5a719efcdb7e1bb0788c1deb7df1dc2cd88e3f31edea2a3e4db09bfec94b9af1281c0d1bf8728bbcbfbeb9b29d7a196ec8314b8eb87c0d701d1dfae96fb188bead8c38f19a7bff3c3f7048989e498cb0fa68fb9aed525e09ae3dae926fbeffedbd111ddb9efb0a52aceefcfde8915b0b9c0b2dd16cc8edbb3c501add8cc88990ccadea19ea32384e9cbcab724a0bee6cb9f0f8288d79ff31a9f8eacb5fd0580d89d8ad1109dddf2a0db4f51890aa403020089030301c101b3008205a196b7a702a0c0bca36095bee1030c84bb2cea0303008900000485000601f4010c96cb9bc0b901d8d4ba8b9d0bd0bde7eea50192c786b9890ac4a380c9fd06ac9f94e109fe95ccf7e90efa8aa3e9ad01fe9996fbaf06fa8dedecf301b88be3a99b06b480ba9adf2bf0fc84f305a7e5d2f6b70f9fcf80d9bf04e1d89fa4a30cc18bfebedb0283959d89bf0bfafecaecc701bd87e9b7ab0aeee3e3c89f30ed8293830aa8d6aff68b0fa4cb86e7cf02a8d9f9f9d107a4ced0eb9501e2ccc6a7bd06dec19d998156b1df839505d2a6b5f4d910a4abb181058c9982a2c507ca93addba70cc68884cceb078485fa89930bfffad0fad70ebdf4fcb3b903fffe9afe9d06bdf8c6b6ff2747a209fd01ea000a06a60103f8ddad87e508a6fbaef501eef2d5c99b04f58babbb8b068388e8c0c304d1ecae96e703f99e9181f9028182f895c101a8b4db80d305879bce87b106a6e8c9defb0b3feb09e146000601f20109b28d85aadb10dc94aa9da70ea9ea92cabf04cdb8d6858b0792ebcbd2870ebcf2f0c4d30c8ac8d8f1eb02ae979cacb70ec6b79fc1dd04ea85e2fca902b7dbcba9c109e1e2f09c8d0ca795e5e98902cae4a9a3d518ba91d0ed07c2c1b6c3b907e8d2f2b7e10f92da97aaad0ce0afffd7c50383fec3929105c9b1b8df8d0cf3b8ddd1d90ac18ec5fef164dd89b9bd0cfcfd8ccee303a0cbd089af6ea1b8b6c70898a8dda9930adddbd2f68f0181aa96b0db0fd5b8e095f305f987a3d0bf018aeec5ade508b4f5eaa0b10682cbd2cdc90dacd2f7c09508beba999dbb0fe8c1be90870afaa8dfedad273bef09c001ec000603e40130a68f9bafc90c84c5f4a4852af0bbb4e8bd06cef28ddcf9208593e7daa52fbb8ec7fcc11acfc08193992a85bae1b5b5339ae187ddbd0ef997e0d1f92de58da196b109c3c3fa8aed22f9e5d4889932afe0b4aab51dc491edc18d2cfa8ccde3a91ae9a7fa9dc72a9fa2dabfe315b3d493d6bb24e9cef3f8d70ac8acc6c8a319fea7a6eabf0592d8e0819714c8d3c0a3b31dddf9e6cbbb2d93f4c6edd718a8a68084af27dea0e0a6cb0dbcfeb2f6971cf2f99398b30887aaccaf8b17bda5acd1a723c79dbfa7a332fd989fc9bf1e91c9d8e0972dc7c4b982b313a6a28bd1ff22dc9cebf49b0df0cea58af31da6c985ad8f26bbefabd597029aa684c9d321869bc58e8b30bc96a5b0a7169af3f7fff325d0eed8a28f10e5a091b8e7209b9af1db830e8ab69e95a11dc0b0feb7bd08d4e2b7ce95188add97f0b131c0fef1eddd0d9fb5cae2992c8bab8ba6d107e9e1e49b8d10ff888ac39520b582eae5b10bc9b4a3fc891affaf849ea55e8cd6edf1109487b7908d2efffcf7d4c50adeb3d0c9812ca59384b0ff0883c9dda5bb26efbf9de9f302cdf5f6deaf1c8497d0dbdb2bba92b0fdf716cec3ea94cf2684becab6eb13f3d9f6f18923a9d4d793a50ebe8690a9fd1df480f0cc990be39c9d86b71b9996fda8d30988b2a9e2f14f3a8609b903020089000003030703e7002c0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block18 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨103,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 3609 0x5a09da9a909abc088b90aa8c79bf70480ccfc870a91c18adf0a85fe829304e6cdfead06ec9fadf501ccefaa8f44a58e8503d2c0d9d70b70e20bba3b000605a901030304a2ff8be68b01aecef6dcff4ad6d28ce702db8ec2c5db03a3d5e9de9f2fa5d4d59304d095b5c6fb01dbe5a0bdef01a583a5cec703b5bb9687bb02d1c2f1b7a304e1fae1f09725da83c6db02b691f3ffcf01d299cfafb703e2d1bfe8ab02a8b9b5a3e504b8f1a5dcd903d4f9818cc160c8ec83b501a990939bf903b9c883d4ed02d5cfdf84d504e687cfbdc904afa5d4cea101baf5bfc59556fd9af4fd02e7b58badf103affcb2c6b53bcc9dbda904dcbbfeaf9101e88be9a68503b8968de19943e5f8d88d04e4d5d9c9f501f0a5c4c0e902b8ecebd9ad04c9a4dc92a103e5acb7c28970fca2b8fd3a9aa7c9d502cad29882c901e6d9f3b2b103f791e3eba504bfd98b83e901cba8f5fadd67b0d1aac502f7e8c1e3b901bdd0b79ef303ce88a7d7e702ea908387cf04fac7f3c0c33ea795978702cedf85cffb01eae6e0ffe303fb9ed1b8d703c4bcd6c9af508cc1c0a304f0fca2b28b01fccc8da8ff02c593b4c1c304d5cba4fab703f1d380aa9f7da2eba19304c7f2e69ecd01d3c2d195c16fcaacc5a90380829cfe9d03c8c9c496e15499af8dd504f5898fffbd0280d8faf6b146c0f0b1eb02d6f8e0eadf01f380bc9ac70483b8acd3bb02c9a0a28ef504d9d892c7e9039fc08883a34f10decf31f803d2000a1880010cfcc290fb09b9a6c5c702b2efaedf18efdca0eb079fd2a7e703dcb6dcb316d688838b1392ecb7d711b19ed1fd0dee8386c906e7cbefe103a4b0a4ad0bd4aee8e90891939db5018adc86cd17c7c8f8d91acf96c116d7bc88cd0fd184f1e50c8de9a6b114bde7eaed10facc9fb909f49588d106b0f9bd9d04cfabd7c3018c908c8f1485e1b2e710c2c5e7b318f2c4abef15afa8e0bb0ea8f1c9d30ae5d5fe9f09848898c505c0eccd9118babdf3e914f7a2a8b51395d4c2db0fd2b8f7a70df0eb91cd2767e70b8801c7000603b80122bccbcb04c5d2a2b703cab5d99d030fb4ac309e14000a09ea010303070044d8e6b5df1dc8dcc38321bda0fc8b4cc1efa7ef2d9aeea7a3068ae4b4c709ffa8edcf3583f799b350b3d6a8eb29a3ccb68f2d9890ef97068886fcbb38f5de9aaf11e5d4a7d315da98e0db40dee78cbf2d96e293910686d8a0b509fb9cd9bd34ffeb85a115d8ea84d540ddb8b0b944d1fce9c11dc1f2f6e538f1d2869d11e1c893c115d68cccc940dadaf8ad21b3d9f7e14cb8a8a3c550acecdccd299ce2e9f150a7b1ecb52997a7f9d92d8becb2e105fbe2c08538e9b9ddf911d9afeb9d15cdf4a4a540d2c2d08909edc9c18134f297ece538e6dca5ed11d6d2b39144c4a9d1851db49fdea921a8e497b14cadb2c39538e5adc9e711d5a3d78b15c9e8909340ceb6bbf721a7b5bbab4cac83e78f50a0c8a0972990beadbb44c09dbcf31db093ca9721a4d8839f4ca9a6af832d82a5aeb705f29bbbdb09e6dff4e334ebaea0c721a3a9a7994ca7f7d2fd509cbc8c85298cb299a909e5b198dd34e9ffc4c138dec3fdc911ceba8aed509b8dafff298b83bda32cffc7f6ab05efbe83cf44bc91a8e11dac87b68509e482bcd74f5ba10ae30394000706ad01eb01c0008228ade8ad318d9e9942cc89f14babbfdd7788ccf97fe882e50191a6eebd019a86a4a90294be9691029d9dcbfd02aedcb7d502b7bbedc102e398fadd02ebf8b0c902fdb79ca1038696d28d038ac6ad830393a5e2ef03a4e4cec703adc484b303d9a191cf03e280c7bb03f3bfb39303fc9ee8ff04f6d6dae704ffb690d30590f4fcab0599d4b29705c5b1bfb305ce90f59f05dfcfe0f705e8af96e302b5a8cd8f02be8882fb02cfc6eed302d8a6a4bf038483b1db038ce2e7c7039ea1d39f03a781898b04a1b8faf304aa98b0df04bbd79cb704c4b6d2a304f093dfbf04f8f395ab058ab28183059391b6ef0597c191e505a0a0c7d105b1dfb3a905babee99505e69bf6b105eefbac9d0680ba97f5068999cde16a82d6a972e28c950184a0f7ed018d80add901b8ddbaf501c1bcf0e101d2fbdcb901dbdb92a501e08aed9b01e8eaa38701faa98edf028388c4cb02aee5d1e702b7c587d302c983f3ab02d1e3a99702d693848d02def2b9f902f0b1a5d102f990dbbd02fdc0b6b303869fec9f038acfc7954f0dc6842efe038e00080fe2010dc6cd93e14accc58dbd1a90a6aaf501f296f9d133a3d8d99d1b85c9a7f93fedb1f0b127cfa2bf8d29b9e8b995119bd987f13683c1d0a91de5b29f854f96f3fed136f8e4cdad06bcc5eae543c2bde4c137b3b68bef1f95a6dacb43fd8fa3832bdefff1df07ecbaa6ab44f2b2a08714b693bdbf51bc8bb79b53a6d1b1a33b88c1ffff0acca39db747d29b979323dfd5cbdf0bc1c69abb30a9aee2f3188b9fb1cf35e980d18b1dcaf19fe742b2d9e89f2a94cab6fb06a284ebc743a7fce5a312ebde82db4ff1d5fcb751dc9bf6bf39be8cc59b0981ede2d34687e5dcaf2295a090fb09f790dfd72edef9a88f16c0e9f6eb0ab1e29e9947b7da97f516fbbbb5ad5481b3af89308eede3d517f0deb2b13cd8c6fae924bab7c9c526a4fdc3cd0e86ee92a932eed6dae11ad0c7a9bd4c8289898933e3f9d7e503a7daf59d40add2eef9349ecb96a71c80bbe58340e8a4adbb28ca94fc9704d7cfb0e341ddc7aabf11a1a8c7f74ea7a0c1d3429898e98129fa89b7dd4ee1f2809536c3e2cef12ab4daf69f1296cbc4fb0687c3eca94f55e60aca0390000602a00101d701bc00821ad2b1cd02dfc58bc1759783eb030cde9a2e8f19000a029b0101bf01b500820303070006c2ecfea19308a8b490f5bf0bf3c2b69e970dd989c8f2c30886f2e2ff9f09ecb9f5d3cb0db7c89afca34f94eab7cf01c1f8b3e1e503a7bfc6b69106f2cdebdee908d894feb3950385fe98bff104ebc5ab949d08b6d3d0bcf50a9c9ae391a1068e89e1fc8907f3d0f4d0b50bbedf99f98d0da4a6accdb907d28fc6da9509b7d6d9aec10d82e4fed7991ab1ce92c5018d9597bcdb02f2dcaa918706bdeacfb9df08a3b1e28e8b02d19afc9ae704b6e28eef930881f0b497eb09e7b7c6ec970ada9b9096ad0cbfe2a2ead901bcf684fab103a2bd97cedd0495a0e0f8f305fae7f3cd9f06edcbbcf7b5274bb50aa20302008903030689b7b6836ab88baf04b4c79fa5030b99802ce20303008900000297000606a70104feaee1c59704dc92bf898705a6fdeecdc90584e1cc91b901aea6e1d2e105f89c88dead01d6f5eedb9304e8f894a1cb47d1fa9eb104c6dbf1e5bb03d9d49fe4e90b43c70a8546000601f50109dc80c0f5e905f6bff3eaad0ebaf284f3b50ad5b1b7e7f907e9a1e1cecd0483e194c3910cc893a5cc9908e2d2d8c0dd0ef7cc87caff0b928bbabfc303c78aa0a8cb0ff0fcfebd8f0d84eda8a3e3099facdb98a701d4abc181af0dfe9e9f95f3099fafe9d5ab05b9ef9cc9ef0dfea1add2f70a98e0e0c7bb07acd18aae8f03c790bda2d30c8bc2ceabdb08a68281a09f0ebafbb0aac10ad5bae39f85038ab9c9888d0fb4aca79cd10cc89cd183a508e2dc83f7e90197dae9e0f10dc1cdc7f5b503c793cbdfd70ff186a9f49b08a6858fdda304c0c4c2d1e70ad5bdf1dc8906effda4d0cd0d84f6d3daef273fad09e301ef000603e20116aec4c1bd830f9d8bfb86977a9aee98bf2ad7b9f6eed307809f96dcb730ddbe9fb2cb22bacd92c4f31ba994cc8e871992ac90a89f1280f3c9f1b303de82bd83db2dbba1c5d9ef09e486e5c7d302d2ce9f90e7259eb4e1b08f1e8cfc9af9a31ac49ff7dded13b2e7b1a781058ff6a4b9a92eed95ad8fbd0b95faccfda10484c286c6b526d0a8c8e5dd1fbef082aef11da887c6c9891696cf80929d07f3ddf3a4c562a5acedd90df9e29be8bd06e8a9d5b1d129b49097d0f922a2d7d19a8d22efd6e49fc11bde9e9de8d50dbbad90fafd06a9f4cac49113c1b1b9bef50caff8f388892efbdfb5a7b127eaa6eef0c525d3beb38add1ec285ecd3f1109f94dfe699098ddc99afad16a59988aa910f93e0c1f3a570efb585cd2ace8ebddbe12785b29ac0ab1ff3f9d489bf11d188c79be70abfd080e4fb17d78cefdfdf10c5d4a9a8f302a2e39cbb9b2c8082a591af29e999e9abc722d7e1a2f4db14b4f09687830da3b7cfd0971abaf4becafb13a9bbf8948f0586caeba6b72ee3e9f3fccb2b9b8dd0e1952489d58aaaa915e6e3fdbcd10ed5abb785e51bece8a680c914dbafdfc9dd06b8bed2dc853095dddbb2992ccd81b896e325bbc8f1dff71798d7e4f29f10879f9ebbb30cbec2fb9ffd05ad8ab4e99101e4ae91cddb4f3db609dc03dc000603e701030307001de29991b5a52dd5dc82e4f11b8cd1aeb0892b80949fdfd515e1c1e8a5d125d584d9d59d138bfa85a0b522ffbcf6d08105e0939686a915d3d687b5f5038acbb3818d12fe8ea4b0d9308fcca48ad50dd2fedea6a12dba84c185b90afdb6fba1852c8fa0cfc2eb09d2d389deb729b9d8ecbdcf06fd8ba6d99b248ec9a6b39701d1fbe0cee321b981c3adfb31acc4b4ddc7148d9ad493ef2480ddc5c3bb11b7d2f18ed321ab95e2be9f0c8cc3ab849b1c80869cb3e709b6fbc7feff19aabeb9aecb16b99f94c9f726ace285f9c313e3d7b1c4db23d79aa2f4a70eb8c7ebbaa31eac8adce9ef0be38088b5871bd6c2f9e4d330e7a9d0aefb0eaadc8acac72e91e1eda9df0bd594a7c5ab28e6d2a79fa706aa84e1baf326918ac49a8b03d4bcfeb5d724e6a6d2d7bd02a9d98cf3892290deefd2a13284a1e181ed1ce5cfa9c7e92cd9929af7b51a9087c6c2cd2a83cab7f2990ce4a0d7a8c11cd7e3c8d88d0a8ed8f4a3a51a829be5d2f104e3c9ae98ed14d78c9fc8b9028e81cb93d11281c4bcc39d639dd9d18310d6e0cb80cf30bde6addfe70e8198e7fbb32b92d6e7d5af08d689a1f0fb28bd8f84d0930680c1beebdf2792ab938dc504d5ddcda99124bce3b088a9028095eaa3f52391ffbec5db55b1f8e1a721e79bcd838d4f37cf09c90302008903e5002b0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block19 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block16 (.cons rankNinePacked7V6component_49Block15 (.cons rankNinePacked7V6component_49Block14 (.cons rankNinePacked7V6component_49Block17 (.nil)))))
      25 2850 0x24edd7d6bf03cfb7a7d3a70184f7b0b4b12fd882b48103afd1fbb0d102c58ae1f0950ff2d691ab03e58bfd8eab01aff3f1afc1038feccf8dfb0185a49aafa90b20b405ac02f34600080ea901158fadc1d0b18b0d9ba1fea1858f189ba1fdb09be710a796ba80efeb03caf3ef8282cf16beffb1c0c5a306d6e8aae1edab19caf3eda0afff1692aed5c182f70e9ea39291d6fb199ea391a0edd311aa97cdf1c1d704cdf582f2d4bb17c280c5b1978f07d9e9bed2bf971acdf5819181eb099fe3dcc2b4c501abd8999388c90cabd898a29fa104b7ccd4f2f3a512c3c18fe1f4d90acfb5ccb2c8dd15cfb5cbc1dfb50ddbaa8892b3b90aa2e4f0b386b102aed9ad83dab50daed9ac92f18d05bacde8e3c59113c6c2a3d2c6c50bd2b6e0a39ac916d2b6dfb2b1a10edeab9c8385a50ca8e79894aa8904b4dbd4e4fe8d0fb4dbd3f494e507c0d090c4e8e915ccc4cbb3ea9d0dd8b98884bea118d8b98793d4f910e4adc3e4a8fd0dabe8ac84fbf505b7dce8d5cff910b7dce7e4e6d108c3d1a4b5bad516cfc5dfa4bc890edbba9bf5908d19dbba9b84a6e511e7aed7d4fae9399db386adc313ada8f5c4f09703c591eee6989f16b99db1a4daf309dcfae6a5edd701e8efa2f6c1db0ce8efa285d8b304f4e3ded6acb701bc9ec6f6ffaf14b0aa89b5c28304c89382d6ea8b17bc9ec595acdf0adffbfa96bfc302ebf0b6e793c70debf0b5f6aa9f05f7e4f2c6fea30fb1ead3e69fcd07bddf90b6f3d112bddf8fc68aa90ac9d3cc96dead18d5c88785dfe110e1bcc3d6b3e579a5bcf7dbed13edb0ffb69ec102bf9fdae7d19b15b3ab9da693ef05cb9496c7bbf718bf9fd985fecb07918eb4b7b1a51a8599f6f5f3f908d788d2a7a6d34f19ed058804ac000602ca010700258f87d74af5a99b44cbf0a318bc95e731cfc5bb05bfeaff518cae8724fcd3cb4ad0c1831ec0e6c71897adcf3dfdcf93059b82e72b81a4ab24d7ebb34abe8cf70bbba1d931a1c39d2af88aa550deabe917fbdfbd3de2818137b8c8890ba8edcd30fcdb8504ed80c950b9c3d124a9e9953dbd98e911adbead0b8485b530eaa6f92a89d1dd4feff3a149c6baa91db6dfed36ca8fc10abab5850490fc8d29f79dd14fcb8b8923bbb0cd1d91f7d542f899990a95cced2ffbeeb129d2b5b94fb8d6fd10b5ebdf369c8da32ff2d4ab03e2f9ef1cf6a9c342dccb873cb3928f10a3b7d335f7a58b09e7cacf03be91d729a4b39b42b7e2ef16a888b30ffecfbb35e4f0ff48d881e11cc8a7a5169eeead3c858ff103a2c3c52988e58922dfac9148c5cdd509c2e2b72fa983fb28ffcb834ee5ecc70fe381a935c9a2ed48bcb3cf4f0184d40bd302c4000607ab0104ae01d4008201d0cafa95039ee0d0a121bd939901efd2e9a503dcf0aec105ab8684cd02ade2c7c503fbf89dd101dbecadf903aa8284852cdec6fd01faf49d8903e891e2a505b6a7b8b102b983fba9048799d1b504eea4bcbb22eba9a703bf96d5bf058dacabcb60fb87c702af90ddd305cbbc89eb018082f6d704f9c5f09f2e8cdd8b03cab889a30598cddfaf6c9cbbab02bab291b705d6ddbdcf018ba4aabb059088d7e744cfc4d303e0faf0eb05af90c6f70182dfa2f302d0f4f8ff05eda0a59701a1e79283059baa8bcb4ff0f8b703ec9ca4cf05bab1fadb018e80d6d702dc96ace305f8c1d8fb01ad88c5e7029493b0ed03e2a986f96585c9f102b39b9ffd04a0b8e59905eecebba502f1aafe9d04bfc0d4a9029fb4e4d103edcabadd70a6fdd502bebcd3e104abda98fd05f9efef8902fcccb28104cae2888d05b1ecf39366b3dfff0482df8c9705d0f4e2a301a4c3be9f02f2d994ab068f84c0c301c3cbadaf02aad698b503f8ebeec17bc8b1b902c9de87c503b0e8f2cb04fefec8d705e689b3dd4f13d8bc32e5038b000807ae011ad5c6a1017afc0bbc03030089030305c6b2b9e702b0ba98e365be88a10312a0bf3280030300892700100b9f011cd9db8feae708d5f9c3be831f8285c8daeb0afea3fcae8704b8f2ebbfdb0fcef8ee8e8f06e19da4afdf11f7a3a6fe9312aaf1c0dff31dc0f7c3aea714d39bf9cff74fbaada39319a3f0ebafff05a08f9f839b1bcc9ba4a08307c8b9d7f39f0d93bcd99ab918a9c2dbe8ed0fbbe7928abd1ad1ed94d8f1148cbc83eac508dab7bde116b4e6bcdac902b184f0ade502e4d38a8fc50dfad98cddf9058cfdc2ffc910a383c5cdfd09ddd2b4dfd114f3d8b7ae850c85fcedcfd5179c82f09e890da0e7baf4f518b6edbdc3a90fc991f3e4f91adf97f6b3ad1499e6e5c581168599989d16c2919eb58502beafd288a102f1fdebea810e8883eeb8b5059aa8a4da8510b0aea7a8b909eafd96ba8d1581839988c10c93a7cfaa9117a9add1f8c51cf4b0d39fdf08f0cf86f2fb02f3bd94cb0b98f9bfe2ff04d3c8aef4d30fe9ceb1c38706fbf2e7e4d71291f8eab38b12c5c78494eb1ddbcd86e39f14edf1bd84ef6a8ff0d88b19bec6aee4f705bae4e2b8931be6f0e7d4fb07e38f9ba8970dae929ccfb118c4989f9de50fd6bcd5bfb51aecc2d88de914a791c79fbd23affaf2d916cfbc808fc102cbdab3e2dd0896ddb589f713ace3b7d8ab0abf87edf9fb15d58df0c8af1ba090f1efc9079cafa5c2e50ce7b2a6e9ff4f15c104d802e50302008903030603e200050394010190caee8504eaeda7d10685e3b1c903c6b781f503bcf6e6917dcab6bd0298c0c0b505f2e2fa8101fbffed8905d6a2a6d557c9c7ad04b1ec80f904a8abe59501e8ffb5c10383f5bfb944c98fe502b1daaccb068bfce697018da486ef04e7c6c0bb04de86a4d7029ed9f58303b9cffefb7aa3cfa7039d8fabcf5de2fbfb01f8d985f305d2fbbfbf05c9bba3db038a8ef48704a584fdff01e5d8ceab04f3f9a9d702b4ccfa8303cfc383fb019096d4a70186d6b8c304e0f8f28f05fbeefc8703bcc2ccb305dfaea8db03a081f98704baf882ff01fbcbd3ab01f28bb7c705ccadf1934dd591eb04a7f7cbb7069588e89d03d5dcb8c904f0d2c2c102b1a692ed02a7e5f789068288b0d50183afd1ad04ddd28af966eefe8104c191b7cd05dc87c1c5039cdb91f103939af68d53eec6b901eee4d0b105c98789fd019cc9bdc304f6ebf78f0691e2818703d2b5d1b303c8f5b5cf0189c985fb02a4bf8ff305fee1c9bf01d2a3fd8505acc6b6d12dedd7a904889090f505f5a1addb03b5f4fe8705a3869aed4f0ccaef2ba60302038a00082101030302938193e502d8cdefd902fbb49dd3030bcaed29e90303008900001d000603eb010fcdf299aacd07f4c28fc10496998ef5e9069dabb5a8fd10c186f5a8e17b899e8dd50589adeaf3fd0790c091a791089489a4c0db0a9b9bcaf3ef0ea9c097da9710b0d2be8dab09879e80beef0b8eb0a6f2830f9cd4f3d8ab11a3e79a8bbf0aedc7b8bb970cf4d9deeeab1182feabd4d301bd80d4b9c70be0dc94b9ab0de7eebaecbf29838a84c702b095b0b7db03b3dec3d1a505baf0ea84b909c995b6eae10bd0a7dd9df504a6f39fcfb906ae85c682cd0abcaa92e8f50cc3bcb99c890dc785ccb5d30fce97f2e8e7028facc280ef0496bee8b483059a87fbcdcd07a19aa280e108a4e3b59aab2744ce09ac01ec000601f5011198bac38bb304a9adfee0df0f90c4d79ab702a1b892efe30b80d8ffb8bf10b4a4abd5ab08f8e393c7c30eacaebfe4af07f4e89dcf850da8b3c9ebf105ecf2b1de890ba0bdddfaf501dd86d9fc910790d28698fd11f7e8ded2d50588dc9aa88107d09bc39de90d83e6efbad505c8a5d7aced0afbf183c9d901b8b9ffcaf506ec85abe7e111d39c84a1b904e48fbff6e510cfa18ea8fb03e094c9fea70ec7aba2b7ff01d89ede8dab0ab7bfcad6870feb8af6f2f308afc9dee58b0de3958b81f707abcee8eccd0cdf9a9589b905a3d8fcfbd10ad7a4a998bd049fde87839309d3a9b39fff039be3918ad52740c009960302008900000303070003030000010400810281002d0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block20 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 563 0xa87d9ef0ab3f1df0adac6d10b86dec10bc982a90c80a0950c9bef8b0cb1fb830ccdc9f90cde92f30ce3d5f10b77df0be7310006018601019998dc930395e39ddf0187a189f50311e39333bb15000c210105c3bfd68d05f4dacee1068da88b8b0310aeac31da15000701f5010502810107000286e7bcd901fbff92890a98a7eaf70a8dbfc0a709fda380af04abf3a1d3078788dbdd0781d4c6b509dcea80bf06f6ec9be509d7b5eb970b60f40b8d3e000701900103028601c9008216e2ccc6db47eca3f08b47b1b8c3c521d4c0abb514bcb3e7fd51e8c0fbd9458b9fe4e706e9bbf7ff50f2eaa2cd37f393a1af12d186b5e50b0eb1a630b60302008948000602b7010af48a95a70184c7a1d7018189e2d902cf82f7a90ae2d6dab10496818dfd6fd6a7e307b5b0f69b048f8690810983aa8aeb0ad4e0deb90b5b8d0af303020089030303b5afcf9b039e98d2a70392cd93ed030dc3852fc256000a2c0101d801c000820600067601030303ea89d9b560d4a9c902a8e186a3030bf1d22e900303008900001c000652010594b3bac7c14fd0cc93d102e9acdf8dbf04babcc4a0ef03e99af29aa704a991fbe0db01be9496e0a505b1d5b38dcd02c6d7ce8d976cf2c4d9dd24a696f39f0b47de0aac440006550103030003000504010303070001a9ebeee6c320a0bffdf314aeeab49d05eee5d6dacd6eb3c2f69504cdb6fcded106bcf8d9d2ef02c691f4d78704b5d3d1cba501bcc6c5eeb73eececcfbd0b3b8809ef030200890000010300815100290101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block21 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block20 (.nil))
      17 639 0x29b8382bc9af701c0ad8e8698a7029fd7f2b793c901c581fe8190f93d818fb08d8102a981d2ad84ed41d5ffab85d314ab859084ab018aaba6cec0a1029781859abceb5d80acb3bef90b2cec06804e000801c001028de9d3cda3028193feefd302e6f4ec8cbd02da9f97aeed02c79ed8a2b555dbffcff103a0a9f0e1cf0399ff86b2e702a19dda89c5038da9b1d597029af2efdadd0b5ff60ddb46000901c001c0c9e98701f78dad8352af8f810317feac3be413000b01c101fac6b9cdae8702f99295e6d5a72183ec8a98e91fcfc8a3c08901e1b8aae6b1917ddbb1f7c78d028fe48ddd88a34b92e3cce5db01dd9bbfb2a6f149debfe68cfb18ca95a284a90b25e105d54b000801c501038a8c8993e902a3e8c6d4b952fcaf92f703ca8da1fbe702b0d7fe9cdf039fc5e5e1d303d6fcd9c48d03a3eaf8a4b503dba1ec86ef02bdc7b5e58503a8908ae7970b66830daa46000801ba0104b6d798d504c6fe80e901c2aa80a30318a6883a8e15000a02930102ec8cef98eccf0390e3d88df7bf03b0efd3f4b18120dd9297ffa157dfafc7cfc90185cbf2d9fd95019cc294a393fb01aeedc8ddd9b301c5e3eaa6f09901d3c4b1d2e4a301d88f9ee1b5d10b1d8705af030200890303070008f2e4a8eb07feb48e9b03eabecbf502f68eb1a50684ffedad02d4e6da897cda90b704fffbe78f03a7ef9dbd048bcbccbf07ab90f4950b70f00cad030200890000030303e6aececf0687a7dacb048afcebf9031690a43501af0009590117a593fd01018a970c940a00062d0101c0ebb3fb02b5b2a28702efd5d98d0314c1c535811500082c0115c5a7ef0101829d0bf203030089030305f5f0f98902c4e7a1cd6ca2b5ef0313aab733eb0303008928001f0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block22 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 3453 0x1fdcce690ef03b7fcc2f8df02e99fa28af104a3cefef2e103f8e2c7adc904c0c499fef504e4b583a7cb02ff98eefac303a389d8a39904b9c8cbe2b301bdedc3f6910b588a0bbb470006028b0104fea6e6a30291c7be8f5b97ea85030d89c931fc140009069101f4e990d3910ba0feccbef50192ee9f96bd08bf83db82a10882968edd9502fb8df888f905a09b9da0c1199386cca503ef9de4c2970b9bb3a0adfb018da2f385c308b9b8aef1a707fccae2cc9b02f5c2cbf7ff059acff18fc713c7dabbab03e4878ca0a30b909cc88c8701828c9ae3cf08aea1d6cfb307f1b48aaaa702eaabf3d68b058fb998edd308b18299b703debbe08fa90b8ad19bfb8d7cc0eed2d508a8d6aabeb907ebe8de99ad02e4e0c7c5910589edecdcd902e5d688bd03d8f0b3feaf0b8585efea9376f5c2c1db08a38afeadbf0bf995dca3b106f28dc5cf950ac898a3c5872752cd0b9401e8000603ff011382daa104bf82cda503c89b9297030ca1c130d2140008048601099095fffcbb0cb186f7f5ef12f2e8e7e8d71693d9dfe28b6ce8c9b78f048dd9c1b0c30acfbbb1a3ab0df0aca99cdf15f1b3cab6b71992a4c2afeb1fd486b2a2d322f4f7aa9c870dce8693f18b10eef78beabf17b0d8fbdda71ad1c9f3d6db1ca282afd3b51fc2f3a7cce939afa9b5d103daa0a1af8513fed4f98e89179fc5f187bd1de1a7e0faa5218298d8f3d903b7fa8c83b106d8eb83fce50d9accf3efcd10bbbdebe98120dff2c3c8852480e3bbc1b904f79fbdaaa1089890b5a3d51cfab5a0f7a9209ba698f0dd0191e29ad9c504b2d392d2f914d787eab1fd17f7f8e2abb11eb9dad29e9921dacbca97cd0490acfda7a507b19df5a0d90df2ffe593c11193f0dd8cf521b8a5b4ebf924d996ace5ad05cfd2aece9508f0c3a6c7c90ac0fbe2c4a30de1ecdabdd714a3cecab0bf17c4bfc2a9f3029dceabfef705bebfa3f8ab0c80a193eb930fa1928be4c717a299acfe9f1ac38aa4f7d32184ec94eabb24a5dd8ce3ef0efeebf6b8f3129fdceeb2a718e1bedea58f1c82afd69ec31dd2e8929b9d20f3d98a94d101ea958bfdb9058b8683f6ed15afbadbd5f118d0abd3cfa51f928dc3c28d22b2febbbbc12483b6f7b89b01d98281a7cf089ae3f19ab70bbbd4e993eb0d8c8da590c510acfe9d89f911fdb6d986d34f508b0b8d03dd0006048e01029801e700820291e2a69f05ac99a4db03eccdafa9030bf1db30b21b0008048d010303030307001dfdc9d1ebad1ebab5e484d91fb48e88b7b11ff0fa9ad0dd22a196f5cfb922de8387e8e523d7dbac9bbd2494c7beb4e90488a4ebafd104c590fdc8fd05bee9a1fbd505fbd5b4958108abf28f93dd08e8dea1ad8909e2b6c5dfe10a9fa2d7f98d0abdd8e185e30afac4f39f8f0bf49d97d1e70cb189a9eb930ee1a684e9ef0f9e9297839b1097eabbb5f310d4d6cdcf9f17a8c0ccb28717e5acdecbb318df8582fe8b199bf19597b71bcc8df096931c88fa82afbf1d82d2a6e2971dbfbeb8fbc30a9e83d1a2cf0adaefe3bbfb0bd4c887eed30c91b49a87ff0ec1d0f586db0efebd87a0870ff895abd2df10b581bdec8b1788ebbccef317c5d7cee89f18bfaff39af718fc9c85b4a31bacb8e0b2ff1be9a4f2ccab1ce2fd96ff831d9fe9a998af1dbe9fb2a5851dfb8bc4beb11ef4e3e8f1891fb1cffb8ab521e1ecd68991229ed8e8a2bd2398b18cd59523d59d9eeec103c8facbe9a90485e6de82d504ffbf82b5ad05bcab94ced907ecc7efcdb508a9b481e6e109a38ca699b909dff8b8b2e509feaec1bfbb0abb9ad3d8e70bb4f2f88bbf0bf1df8aa4eb0ea1fbe5a3c70edee7f7bcf30fd8c09befcb1095acae88f710b3e2b795cd10f0cec9aef911eaa6ede1d112a792fffafd12c5c98987d31382b59ba0ff13a0eba4add54f48c20a03e400050e9901030301f601e3008204acd1e6897d97e5ed02b2a29aaf030ae1f42fd403030089000000000489fbd6e7b91f979ee3c1b5039eb0caadad1eabd3d787a901c79ab1b9951cd4bdbe93915bcfa4ff891be8f2b1d98525cbb28080cd17cefaf3b6c924dfe6f3c6c116e3afe6fcbd2388d0dad2a9158c99ce88a5229d85ce989d14a0cec1ce990da2b2fba99728afd68883930cb6e7eeef8b27c48afbc9870adfd1d5faf325ecf4e2d4ef09f486c9c0e72581a9d69ae305da8f8b9eab20e7b297f8a704eec3fee49f1ffbe78bbe9b0397ade5f0871ea4d0f2ca8302abe2d9b5fb1db985e68ff71fd3a1c4acd311d6eab7e2cf1ee7d6b7f2c710eb9faba8c31d90c09efeaf0f948992b4ab1ca4f592c4a30ea8be85fa9f188afdd4a1e70a8ec6c7d7e3179fb2c7e7db09a2fbbb9dd715c89caef3c307cbe5a2a9bf14dcd1a2b9b706e09a95efb328ebd8e8eeb11aefa1dca4ad28808ddcb4a51a83d6cfeaa126a8f7c3c08d18acc0b6f68925bdacb7868117c0f5aabbfd21a3b4f8e3c513a6fdec99c120b7e9eca9b912bbb2dfdfb51ee0d3d3b5a110e49cc6eb9d1df588c6fb950ff8d1bab19108fab5f48c8f2487d980e68b088eeae7d283239c8df4abff06b7d4ceddeb21c4f7dbb7e705cc89c2a3df20d9accefddb19db9188d8d90bded9fc8ed518efc5fc9ecd0af38eefd4c903f4f3a9afc71f8296b689c31883faefe4c14f40db0a048100050c8b0101050081000002cdddd3ede523bdb9bab5059ba9f8e1bb02f189deae8b02bec0ebb183049cf3d9a8e7058c8d90a4d96a95cebb8101d9af85b6f304d9c49da7d103d186aced9b0b3c930aaa4b000a03e80126efc8d2c3df16b3eff6cd832284cd839dcb11c8f4a7a6ef18aed5e4d1a307f2fd88dac713c3da95ab8f038881b9b4b327f4fecdaaab17b9a5f1b3cf238a82fe849712ceaaa28dbb19b48bdfb7ef08f8b383c19314c9909091db048db7b49aff1293d2a8bed101d7f9ccc7f50da8d6d998bd29b58cc1dfe103d2dfbacc951fdf95a393b92baff2afe4811af499d3eda5139988a3a59d02ddafc7aec10eae8cd3ff892abac2bcc6ad04d895b5b2e120e4cb9dfa852cb5a8aacacd1bf9cfced3f115a3f498f2b504e89bbcfbd910b8f8c9cca12cc5aeb293c506e381aafff922efb793c79d01f885dbd9e51e84bbc4a18916a9aa93d98105edd1b7e2a511beaec4b2ed0182d5e8bc9107e8b7a5e6c523f4ed8eade902fdbbd6c0b11f89f1bf87d547fdeeeda71cd4b3d7b4cb28a590e4859317e9b8888eb71ecf99c5b8eb0e93c0e9c28f19e49df692d709a8c59a9bfb01cdb3e9d3f31dd9e9d29b9729aac6deebdf18eeee82f5831fd4cfc09fb70f98f6e4a8db1ae9d3f0f9a30aadfb9582c718b49689a69907f8bdadafbd13c99aba8085038dc1de89a909f3a39bb3dd25ffd983fb810588a7cc8dc92194ddb4d4ed02d2e9e4babf1edf9fcd81e32aaffcd9d2ab19f4a3fddbcf27fabef1ffa117bee69688c525c5818aac974f39890a9803de000a05dc0102b3a1c5c3c102b5e990fce502baf8a7efad02bdbff3a8d102caa5ecc78502ccedb880a902d1fccef2f102d4c49aac950ab5eac3d0e70ab8b28f8a8b0abdc1a5fcd30ac088f1b5f70acceeead4ab0acfb6b68dcf0ad4c5cd80970ad78d98b9bb0afaf7b8dbb30afdbf8494d70b82ce9b879f0b8595e6c0c30b91fbdfdef70b94c3ab989b0b99d2c28ae30b9c9a8dc48703bdbbafd8d903c082fb91fd03c5929284c503c7d9ddbde903d4bfd6dc9d03d787a295c103dc96b9888903dede84c1ad0bc084ade5ff0bc2cbf99fa30bc7db9091eb0bcaa2dbcb8f03ebc3fddfe103ee8bc999850bcfb1f2bdd72734ef09fd01ef000603e3010ef98faa90ab07fc8f9cd49f28f3eb8dd68721f6eb8099fb2df7c6c8e7bf26fac6bbabb31980c6a0b39b1283c692f78f0e90fceea1e70793fce0e5db288bd8d1e7c3218ed8c4abb72d8fb48cf8fb2692b3ffbcef1898b3e4c4d7119bb3d788cb2595e1d6a7c51e98e1c8ebb9109ee1adf3a109a1e1a0b79515a2bce984d90ea5bcdbc8cd2bbcc0d0b528a098bf8ea924adcf9ab9811db0cf8cfcf50fb6cef284dd08b9cee4c8d114baaaad96950dbdaa9fda892eb58690dbf127b886839fe522ddaaa2dbf91be0aa959fed0de6a9faa7d506e9a9ecebc912ea85b5b98d0bed85a7fd812ce4e198fee925e7e18bc2dd21f597e6edb51af897d9b1a90cfe97beb991068197b0fd851281f2f9cac90b84f2ec8ebd2bfccedd90a524ffcecfd4990a88a0c2f993038ba0b5bd872482fca6beef1d85fc9982e32986d7e1d0a72289d7d4949b148fd7b99c830d92d7abdff709a08e878acf02a38df9cec3239ae9ead0ab1c9de9dd949f289ec5a5e1e321a1c598a5d713a7c4fdadbf0caac4eff1b320a4f2ef90ad19a7f2e1d4a10badf2c6dc8904b0f2b99ffd10b1ce81edc109b4cdf4b1b52aaca9e5b39d23afa9d7f79108b7fbcb9c8b01bafbbddfff22b2d7aee1e71bb5d7a1a5db3ea994cad528b3859388c90dbbd786adc34f32ab09f703dd000601f801030307000f93aee1d8af01e4be8798cb08b0b4a7f5830bd6afb8a39f0bbfab9f9cab0ee5a6afcac704dcb0e5b8ff0882abf5e79b09d5a9bdfea90cfba4ceacc502f2af849afd0698aa94c9990681a5fbc2a509a7a18bf0c10ff397acccf902c4a6d28d950fae8ae1b89d01ff9a86f8b908cb90a7d4f10bf18bb8838d0bda879efc990f8082afaab504f78ce598ed089d87f5c78909f085bdde970d9680ce8cb3038d8b83faeb06b38694a987069c81fba29309c1fd8bd0af108df3acace702df82d1ed8304b2809a849107d7fbaab2ad0ea3f1cb8ee57580f0cf8102c7feb8e68f05edf9c994ab07c0f791abb9272d8609cf0302008900000103008101fc002d0101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block23 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block22 (.nil))
      24 1164 0x3031780038206000603da012bc590fb1eaebdc740de91ed0301938c0dd712000634012ad402cf008254ecb6c103e9ede5e505b4aebdb70315eaf13bd41a000a2d010c99c6f3010194870dbc0a00062d012df494d502e7e5ece977f7a4a30315fd8c3ade13000a2f010ec38fc1010195960d960a000602f80101b190eea70491b4a2a305c1c5fca1031692a939b815000a6c0102e3c889b1d103dedad18fe10390bab39ccf1bcbd996df03cca895d5f703ea9f86f2cb09999ddcf502bee392bdfd02cddecb8ca703b9f5da9c8d0193a79e89af0b5bd40d8a0302008949000507a101c8dec69d02efd1a9f103838adbdb0315e9c539830303008918000607910117e2cbc30580f0df1fbdd0870cdbf5a30ef3ced71c91feab16ced39b03ecf8b71abc95bd07dabad902978fc90fb5bf9d11cd98d11eebc8a519a89d9506c6c2b11fefa9b10d8dcecd07caa3bd14e8d3911780acc5049ed1e11edbb1890bf9d6a502c8e8f30fe798c70aa3edb717c29d8b19d9f6bf06f89bdb01b4f0cb0ed3a09f05a2b2ed12c0e2c10cfdb7b11a9be78510eaf9d31e89a9a714d8bbf5270187ac0cd101a2000602bf0105e28daea302bcaaa68f69b8e28503148bc4378a14000b4b01030700030305850284090006450115c88ec7459c91835d8692a1036fee0c8a03030089030304ca028400826987bbb503f2c2c3a905b7a087a30310cdba34d4030333000804f10103b501f704000604f1010bfcf3a0cb089986b0d751acd0ef1487948ffb0193f3e0b714c9db9fc30d8281bfdb099e94cfe707ac9e97ed03c8b1a7f9139aabf7910fb6bf879d13dcf386d90ff98696e508b1acb6fd04cdbfc78915a4c8b5b111c0dbc5bd09f981e5d5069594f5e10abbc8f59d06d7dc85a916a9d6d4c112c5e9e4cd10d3f3acd30cf086bcdf05a8acdcf701c4bfed8305eaf3ecbf028786fccb11d981cbe30df594dbef0c839ea3f5089fb1b48157d7d499148dbf93a5129bc8dbab0eb7dbebb70cc5e5b3bd2762aa0bdd03020089030306929a82c50691ac82f1068fd083c9068ee283f5068abc85d10689ce85fd0687f286d5068784878105fb808be905fa928c9505f8b68ced05f7c88d9905f3a28ef505f2b48fa105f0d88ff905efea90a502e2cbdbeb02e1dddc9702e081dcef02df93dd9b02daeddef702d9ffdfa302d8a3dffb02d7b5e0a702cbb1e58f02cac3e5bb02c8e7e69302c7f9e6bf02c3d3e89b02c2e5e8c702c189e99f02c09be9cb029cfdf7d7029c8ff883029ab3f8db0299c5f98702959ffae30294b1fb8f0292d5fbe70291e7fc930285e480fb0284f681a702839a81ff0282ac82ab01fe86848701fd9884b301fbbc858b01face85b70586feba9d058690bac90584b4bba10583c6bbcd04ffa0bda904feb2bdd504fcd6bead04fbe8bed904efe4c3c104eef6c3ed04ed9ac4c504ecacc4f104e886c6cd04e798c6f904e5bcc7d104e4cec7fd01d7b093c301d6c293ef01d4e694c701d3f894f301cfd296cf01cee496fb01cd8897d301cc9a97ff04d8cacce504d7dccd9104d680cde904d592ce9501c7f499db01c7869a8704d3b6ceed4f0eccac338e0302008900000000030302d301ec008203030704f0002c0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_49Block24 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],81,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block21 (.cons rankNinePacked7V6component_49Block19 (.cons rankNinePacked7V6component_49Block18 (.nil))))
      23 2665 0x30303030600030306000e9ed0afcf19acdca49307c1e1f5c712cfedea8b228f97998b059690f5fb1bb2a8df8326c0b4d3c721e992d4af04f08cb19f1b8ca49aa7269ab08eeb0dd2c7a69718e0d39adb06f5d8ec8f1283e4e0d317caeadaf522d8f6cfb910edfca0ed1bfc8895b103b49facdd0ec2aba1a124dec38aa907e5bce799038e9ae8810e9ca6dcc524b8bec5cd07bfb8a2bd16fee1d1bd228cedc68110a1f397b51bafff8bf9029c8d99ed0daa998eb123c6b0f7b906cdaad4a9168cd483a9219adff7ed0fafe5c9a11abdf1bde515e6cfbecd20f4dbb3910f89e184c51a97ecf98901d08490b50cde9084f922faa7ee810681a1caf10bc8a7c59316d6b3b9d704ebb98b8b0ff9c4ffcf1fb8eeaecf02bfe88bbf18dbfff4c723ea8be98b1f92e9e9f30299e3c6e318b5fbafeb23c487a4af0afc9ebbdb168aaab09f049fb081d30fadbbf69714f4c1f0b92082cde4fd0e97d3b6b119a5dfaaf55df6c2a10bec82b6e522889a9fed058f93fcdd0ad699f6ff15e4a5ebc303f9abbcf70f87b7b1bb14cebdabdd1fdcc9a0a125a3cf9ac34f3af306e803a3039b000803e20104f3f6f5a0f704bee6feb9ab03d4c790ea93039fb79a82c70195e7c7fccb60d7d194ff18f0b6fab7df18bba783d09312d3c884a5eb129eb88dbe9f11b4989fef8710ff88a987bb0ef5b8d781bf0ec0a8e099f30dd688f2cadb0da0f8fbe38f0d86b180afa90cd1a189c7dd0be7819bf8c50bb1f1a590f909a8a1d38afd08f391dca3b10888f1eed49907d3e1f7eccd01ec82f8c2a501b6f381dad94cd3948bc117c39da3f51787f2e28ff116d2e2eba8a515e8c2fdd98d15b3b386f1c104b1a5ffda9503fc9688f2c90391f69ba3b102dce6a4bbe55396d2b5e91e86dbce9d18ade684f0fd17f8d68e89b11290f78edf8911dbe797f7bd10f1c7aaa8a510bcb7b3c0d90eb2e7e1badd0dfdd7ead3910d93b7fd83f90cdea8869cad0cc3e08ae8c70c8ed09480fb0ba4b0a6b1e30aefa0afca9708e5d0ddc49b08b0c0e6dccf07c6a0f98db707919182a5eb01a9b282fbc374a28c93f70a829ec4df18cef1becf8b16c5a1ecc98f169091f5e1c315a5f28892ab14f0e291aadf14d69a95f6f914a18a9f8fad13b6eab1c0951381dabad8c910f88ae8d2cd10c2faf1eb810fd8db849be90fa3cb8db49d0f89839280b70ed3f39b98eb0de9d3adc9d30db4c3b6e2870d99fbbbaea10ce4ebc4c6d50ccaa3c992ef4f28d305ea038103da0006570106000294d7aad78f8102829999db85d1038dfbe99fcfdf02fbbdd8a3c6af018fe9ebd2cac701e0d7c082f5db02898eaa9b8ba52ff8cec698ed58afb8deaeb71dbabdca8fbd029f8783b797bf0b23c705c051000807ec0102eacef0af289a8881d345bbaf9b25f4f4c0bf3594f3e7b321aacdbe9732efe0a69f1f85b9fd8327b5fee0bb13cbd8b79f2590eb9fa711a6c4f68b20c6c49cff0cdc9df3e31ea1b0dbeb0ab78ab2cf41f79e8125f1b0afa537b6c397ad23cc9cee9132ec9c95851f81f5ebe930c788d3f11cdce2aad5258da78e8d11a380e4f122e893ccf90efdeda3dd1e9deccad10ab3c6a1b51bf8d989bd088eb2e0a1358aa7b3e521a0818ac932e593f2d11efaedc9b52e9aecf0a91ab0c6c78d2bf5d9af95188bb385f920bbf7e9b10cd1d1c0951e96e4a89d0aacbdff8119ccbda5f505e296fcd917a7a9e4e103bd83bbc532e1cfe1b71ef7a9b89b30bcbca0a31cd295f7872bf2959dfb1887eef4df29cd81dce715e2dbb3cb1e93a097830aa8f9ede71bee8cd5ef0883e6acd317a3e5d3c703b9bfaaab14fed292b30194abe99730b8f88f891cced1e5ed2e93e4cdf51aa9bea4d929c9bdcbcd15df97a2b127a4aa8ab913ba83e19d09c4f0cccf2ef4a9ddf3079fdd8bbb2ccf969cdf22da8388910eefdcdef504fac9caa74f6f820cf8038e000807ec0119f20287008204ace4c8a37d9febaf02b2a4f1c50318a3e138b21a000a09db0105caf1c4e2d2990fabd5acfa89d509c0a0e594ed8d13a184cdaca4c911aaffa5f9a2f501dee6f5fccef115a0aec6abbde905d49696aee9e50fbe9ed092b8ed199f82b8a9f0a913b3cdf0c4d3e103e7b5c0c7ffdd01f1b09994fe890bd29481acb5c505e6dfb9c798fd0fc7c3a1ded0b907e1b789e0a6b711c29af1f7ddf30bd6e6aa92c1ab15b7ca92a9f8e713c1c4eaf6f79303f5acbafaa38f17b6f48ba9928707eadbdbacbe8311d4e495908d8b0288cbe593b98715ca93b5c2a7ff05fdfb85c5d3fb0487f5de92d2a70de8d9c6aa89e307fda4fec4ed9b11de88e6dca4d70c8ec293dbcef315efa5fbf386af1083f1b48de9e737d9849195e317eecff4f29fcf08a2b7c4f5cbcb02b782fd90af830c97e6e5a7e6bf1681ef9f8bb5c706b5d6ef8ee1c34aa2a7a9c4fb0aab868fc0fcb708b580e88dfae31295e4d0a5b29f0caab088c095d7168b93f0d7cd930ea587d8d9a3911885ebc0f0dacd129ab6f98bbe8502ce9ec98eea815899a1dbe8ad0ab8fd89f39fe904cdc8c28e83a10eaeacaaa5badd1898b4e48989e508cc9cb48cb5e102e0e7eca799990cc1cbd4bed0d50acbc6ad8bcf8114acaa95a386bd0ec0f5cdbde9f518a1d9b5d5a1b110bbcd9dd6f7af6fb4eddaa3ab14b0fcbe8992a304e4e48e8cbe9f02eedee6d9bccb0ccfc2cef0f48706e48e878bd7bf10c4f1efa38efb08dee5d7a4e4f912bfc9bfbc9cb50cd494f7d6ffed16b4f8dfeeb7a90eceecc7f08da718afd0b087c4e310c9c498899ae14f1bae059a04aa0006058d0107003388c590bd19c3eea1a92982ada3810fbdd6b3ed14f5fdc8893df993b8f50aefe5dacd33f2fbcbb91b98db97a101d484a88d1192c3a9e53a95d99ad13fce80aeed2689a9bfd935c7e8c1b11c8391d29d0fa0e69ad338a3fc8bbf059acead972e9de49e8333d68bb29f1a91b4c38b29cff3c4e3108b9cd5cf39f8e981b720b49292a32ff2d193fb16adfaa4e71be6a1b98302a1cac9ef11e089cbc73ae39fbcb30a99958eff339caaffeb12fda1c329969392af2ecebaa6cb1589e3b7b724c8a2b98f0b83cbc9fb34f197f5e31bacc186cf2aeb8088a711a6a9999316ded0adaf3fe1e69e9b0cd8b8bff335dbceb0df28f9a2f9950fb4cc8a811ef38b8bd905aeb49cc50ae6dbb0e133e9f1a1cd60c3c3a529e3d9b4911189b8fff93a8ccef0e50783a192bd3086b783a935bede97c51bfa87a8b12bb8c6aa8911f3efbaf50591c483ab2e94d9f4973dd398f5ef248ec286db29c6e99af7108292abe31fc0d1adbb05fbfabea73be1bbe6dd229ce4f7c931dba3f9a11896cd8a8d0bb4a1d2c334b7b7c3af27d58c8be54f75910bfe0302008900000303069901e100820289b48dd971dfbcdd25f5949f0314eba5349f03b100082d0114c8c2ab010182910be603030089030304ece5a38d0198d7808102bbb7a38b0313a8cc33b825000801c3010dc6f49f0defa0d30ebff9bb0ee8a5ef10b283f310dab0a711ab898f11d3b5c3038bb2b903b3deed0484b7d504ace48905f6c28d069eeec106efc7a90797f3dd0bcce1b50bf58de90cc5e6d10cee93850eb7f1890ee09dbd0fb0f6a50fd9a2d901919fcf01b9cc83028aa4eb02b2d19f03fcafa304a4dbd704f5b4bf059de0f3148e90b114b6bce5158795cd15afc28106e7bef7078febab16809ae9277ad20bc503020089030359d0b5cf0197e4cacb04c3d689d903129aa532a60303008901bf002b0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block25 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 2850 0x1ba4cef9efdf23f6b0b2ddc30f9ac386d4cb17eca4bfc2af1d85dbbe82e325d7bcf6f0c710fbcfcae7cf19cdb183d5b320c7f4c6a8eb039aa5e1b28f14bde8d38dd71d8fca8bfbbb22a9818abbef04fbb2a5c593169ef597a0db1ef0d6d08ebf1099ef9dd39118ebd0d6c0f5048fe3aab7fd0ce1c4e3a5e111fafbe1e6951accdd9ad3f905f0efeecb810ec2d1a7b8e515bd94ea8c9d1e8ef6a2fa8109b388f6f1891284eaafdeed179ea1ae9fa11ff082e78d850b9495bb848d13e5f6f3f1f12083e082feb502d6919e87d913f9d48fe3a11ccbb5c8d18521e4ecc791b904b79de29add15dae0d3f6a51eacc28ce48925a785cfb7c107f9b6eac0e5199cf9dc9cad21eedb958a910188e1f5e68509dac3aed3e91afe86a0afb123cfe7d99d9514f980a6e1e71dcae1dfcfcb08eef4b3c6d311c0d5ecb4b716da8ceaf4eb1fabeea3e2cf0ad080f7d9d713a1e2b0c7bb1a9ca5f39af322ee87ac88d70e9299ffffdf16e3fbb8edc31bfdb2b7adf724cf93f09bdb0ff3a6c492e318c587fd80c709eea0cac59912c08283b2fd23e3c4f58ec506b5f69097e90bcfad8ed89d14a18ec7c68125c4d1b9a1c9089782d4aaed1fbfcbbfd3ff0291fcdadda313b5bfccb8eb1c87a185a6cf0db0b9d2eba116829b8bd98507abb3d99dd74f46840b8503df00066f01029801f8008204c199bf9305bceee9bf05fad9bed5030ab2d630931b0008680104b6d0f3f2d304dd8983d18302ebb5cc8c8d0391eddbeabd5cbbecae8505b38b8ad38104efacd2dbbf0293c2d3c0d701cfe49bc99502b9fae39f8704d286aac2ad0b418c0adf4600060484011e8e999701efd3bb9302d8b68c910309d4f12eea0303008918000603f601030307002288f3d19dc913eef98ce8e520d7ab89defd12bdb0c5aa991df499fae1e50fda9fb6ad811cc2d1b3a3990ea8d6eeeeb515cae6cdea9d07b0ec89b5b914999e86abd105ffa3c1f6ed11b68cf7aeb9039c92b2f9d51084c4afefed01eac9ebbb890fabe08c90c70191e5c7dbe30dfa97c4d1fb28fcc485fcf70b9786b5d4e32699b2f6ffdf09e5bdee969724e7eaafc19302edd388dd9b1defffca889701bc8ac19ecf1cbeb782c9cb27f5a0b8819719dba5f3ccb326c3d7f0c2cb18a9ddac8de7138de087d6a304f3e5c3a1bf11dc97c097d703c29cfbe2f30ef986b19abf5f8bece5db0dc7bde9dbf328c9eaab86ef06cfd384a2f721d1ffc5cdf3059e8abce4ab20a0b6fe8fa702baf9ade7931dbda5ef928f0189b0e6a8c71c8bdda7d3c330ccc2c9a11bb2f983f49d289bab80eab51a81b0bcb5d125b899f1ed9d179e9fadb8b92486d1aaaed115ecd6e5f9ed1d8ee6c4f5d50ef4ec80c0f11bdd9dfdb7890dc3a3b982a518fa8ceeb9f10ae092aa858d17c8c4a6fba509aec9e2c6c116efe0839bff08d5e5bee79b15be97bbddb307a49cf7a8cf12db86ace09b04c18be8abb711a9bde5a1cf038fc3a0eceb10d0d9c1c2a902b6defd8dc50f9f90fa83dd018596b5cef90ec6acd6a4b72cb291efd30dedc8b2c5914f3de10acd03020089030301f201ed008201050081000003f2000605da01098ae9b2e4970ddcdd99b3d308d5a6c3a0cb0da79aa9f08707eaa0e499b30cbc94cae8ef07b4ddf4d5e70c86d1dba5a304adab9b8104d6a191eabd0dfa88df89b504a0dea2a6f10d8f8380829d03b5d8c39fd90cd9c090bed1038095d3dc8d0acdf1e2ecd574c7a68a910a98aef3a9893f84b6c6c509ada994a1f10dff9cfaf1ad08f7e6a4dea50dc9da8bade101c7b5dba3bf0699a9c1f2fb0191f2ebdff305e3e6d2afaf26ed8cd8db04f8e0f3a8970e9cc8c0c78f04c39e83e4cb06ec97f78ca90bbe8bdddbe506b6d587c8dd0b88c8ee98990db1c2e1bff703d898a4ddb306819298859127399b0ab001eb000603e5011ea585d8d1fd0cd7fcfc8da914edb78e8ba103a0aeb1c6cd01fe99f8fde91be0dce7c0b523f696f9bead12a98e9cf9d9208fd9cfe4810ec2d0f39fad16d88b859da5058b82a8d8d103e8edf08fed1dcbb0ded2b925e0eaf0d0b11493e2948bdd0bad9de5e9b3258fe0d4abff01f5cf9ba2d71bd89289e5a31ab5fdd19cbf08e8f4f4d7eb10feaf86d5e32ae0f1f598af0d97f1dcfbb726fab4cbbe8303e0a392b4db1dc2e680f7a71ca0d1c8aec30ad3c8ebe9ef12e982fde7e7019bfaa1a39310ed99cb9fbf2acfdcb9e28b07b5cb80d8e321988def9baf1ff5f9b6d2cb0ea8f0da8df716beaaec8bef04f1a28fc79b12d7edc2b1c3018ae4e5ecef09a09ef7eae72382e1e6adb321e0cdade4cf1093c4d19ffb18a8fee39df306dbf686d99f29a4fda3be9517d7f4c6f9c11fedaed8f7b90ea0a5fcb2e50cfe91c3ea8126e0d4b2accd03c6c2f9a3a51da985e7e5f12b8fd19ad09919c2c8be8bc521d882d089bd108af9f3c4e90ee8e5bafc8528cba8a9bed105b196f0b5a91f93d9def7f516ad95b0d5cb04e08cd490f70cf5c6e68eef26d889d4d1bb25b5f59c88d713e8ecbfc4831bfea6d1c1fb0ab19df4fda701cad9c6dafd1bad9cb59dc923c2d6c79bc111f5cdead6ed098f89bcb4c322f1ccaaf78f1a8b87fcd4e54f36bd0aaa03df000a03e90101df84959af90bc5a6c2b6fd288a90e3c50a8eacbdffc90cef86cdfabd07a0b8b590e10bb88cc9c38905e9beb0d9ad0adccfc7a7af058e81aebdd309a5d5c2effb03d787aa869f06b7e1ba81936993a197b70580e7b5c9df0ee789e2e5e30da2f5e5babb07d4a7ccd0df0bebfbe18387069dadc899ab08fe87d8949f03afb9bfaac307c78dd3dceb01f8bfbaf38f06ebd0d1c191019d82b8d7b505b4d6cd89dd0f9af8faa5e102c6e2c49af50cad84f1b6f9018fe8bfe3c10af68aecffc534abbdc7e70a9acdeae3eb0eb2a1ff969308e3d3e6acb70dd6e4fcfab9088896e490dd0cfba7fadedf2730e00a8101ec000601f301058db09f88ff0fc1e5e9c5db04e58eb0d1930f99c3fb8def0494cad3e1bb0ec9809e9e9703eca8e5a9cf0ea0deafe6ab03d897ee8dd90e8ccdb8cab503aff5ffd5ed0de4abca92c902dfb2a2e6950d93e7eda2f102b790b4aea90cebc5feeb856de78c978d0ba29cd6d3e945c59ddfa10af9fae89bfd0fd7e2e7e6c90aa9b78baca50fafc0f9aedd0a81959cf4b90f9bb08292e709ed84a5d8c30ef38e93dafb09c4e2b7a0d70ea2cab6eba308f49edab0ff0dfaa8c8b3b708cbfcebf9930de697d197c108b7ebf4dd9d0dbdf5e2dfd5088fca86a5b10da9e4ebc3df07fbb98f89bb0d95d3f4a7e9272eca09f201ed000503eb010504010303070014c6faced1991fe49baec5d504b5a3d3b0ed0fd2c4b3a5a915fbaef7edf52198cfd7e2b105e9d7fccdc91186f8dcc28518e497caa7ad2481b8aa9be908d2c0cf878113efe1aefbbd1a98cbf3c48925b5ecd3b8c50a86f4f8a3dd15a495d898991af2e68892b7269086e886f30ae18f8cf28b15feafece6c71ca79ab1af9327c4bb91a3cf0c95c3b68ee717b2e49683a31f908383e8cb2aada3e3dd870efeac88c89f1a9bcce8bcdb20c4b7ad85a72be1d88cf9e310b2e0b1e4fb1bd08191d9b727cabcfb94f37ea4c08bcf17b8e5fff4c722d686dfe98328fef1a4b1cf02b2d8e9a8ab18ed9aa991a3248abb8985df2be7d9f6eb87059bc1bbe1e31bd682fbcadb26f3a3dbbf972d9c8ea087e306cff5e4febf1d8ab7a4e7b728a7d884dbf32df6a8b4d69107aa8ff9cced1de4d1b9b5e52981f299aaa12faadcddf2ed08dec4a2e9c91f9985e2d2c12ab6a6c2c6fd2a8c95aec50bc7acf5a3812281eeb58bf92d9f8f9580b501dec0becba10cfbe19ebfdd23b6a2dea8d52ed3c3be9d9102b8dad399cf0dd5fbb38e8b2490bcf2f7832fadddd2ebbf03ed8efcb6ab0f8aafdcaae725c4f19c93df30e291fc889b04c7a99184d90fe4c9f0f995269f8bb0e28d31bcac90d6c905a1c3a5d38710bee485c7c3168db4b5c1e14f2aab09d2030200890000030300000103008103ef00310101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block26 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block25 (.nil))
      23 3340 0xfb0b0c3010187d70d920a00060987010187ceacc504f0feb9d903d8ef8bd30314928239a615000608cf010a12f00133b1b4f933a2b0bd3384a7c532f5a38932aa8cdd329b88a131fcffa931edfaed309bbca5308cb7e92feeaef12fdfaab52f9494892f858fcd2ee786d52ed882996198a7bf6189a38360eb9a8b60dc95cf6090ffa36081fae75fe3f1ef5fd4edb35e82aeeb5df3aaaf5dd5a1b75dc69cfb5cfb86cf5cec82935ccdf99b5cbef4df57d6bdc357c7b98757a9b08f579aabd356cf95a756c090eb56a287f3569383b754c0c4ef54b1c0b35493b7bb5484b2ff53b99cd353aa9897538c8f9f52fd8ae320ade181209edcc52080d3cd1ff1cf911fa6b8e51f97b4a91ef9abb11eeaa6f51d97e8ad1d88e3f11ceadaf91cdbd6bd1c90c0911c81bbd51be3b2dd1bd4aea14e94d3c74e85cf8b4de7c6934dd8c1d74d8dabab4cfea6ef4ce09df74cd199bb1a81efd919f2eb9d19d4e2a519c5dde94c86838f4bf6fed319a7d4f14f0180e20ce702c2000605dc011a9e02b7008203b5b8eca30288fc83d705c9d19bdf049d94b39303d8b391b702abf6a8eb05eccbc0f304c08ed8a7049ea7dbdf02f1eaf39318f1a1fb058683a2cf04c1a280f30394e598a73bebc78f05a8fdc7e301c5f7deed19baf6a103da908ea902add3a5dd01e8f284813cb59bb503fd8ab3bd02d0cdcaf102aee6cea90182a9e5dd04c2fefde50396c2959902d1e0f3bd01a5a48af104e5f9a2f903b9bcbaad0480c4ada102d487c4d50694dcdcdd04e89ff49104a3bed2b502f781e9e91e8898d1058b9a99a504e9b39cdd03bcf6b49163fce2f905d18ee3cd058cadc1f103dff0d9a50186f7888d05f48988e10291839feb64c6b79f04a59bcfa702f8dee6db02b3fdc4ff0187c0dcb304c895f4bb039bd98bef02f9f28fa701cdb5a6db058e8abee303e1cdd697039cecb4bb01f0afcbef05b184e3f70484c7fbab21c292b5058ed4938902b5dac1f101899dd9a544bcb7c905b1ceb89d02d8d4e78501ac97feb903e2e0fee302b6a4969705f6f9ae9f04cabcc5d367b6dcdd05d4c8ddb101f1c2f4bb4f138ed437e8038d000806fe015ddbb79f0d80edc33dc1ffeb55e2c8ff668aa3f315afda9745f0ecbf5e91b5d30deceaab268db3bf56cec5e705f3fc8b169bd6ff2ebca0935efdb2bb0ea2e8df4ef0d6e167919ff52ed79fad46f7e8c1579fc3b506c4f9d937868c814fa6d59567fd9cdd17a2d38147e3e5a96084aebd07b0f6c11fd1bfd55092d1fd68b39b91319b95e549bbdef91181deb129a2a7c539ca82b951eacbcd19b0cb8531d194994aa7dbe162c8a4f52a8ea4ad42aeedc152d6c8b501fbfed932bd91814addda9522b0b5a73ad0febb0296fdf31ab7c7872adfa1fb42ffeb8f0ac5eac722e6b3db3bbcfba353ddc4b71ba3c3ef33c48d8343ebe7f75c8cb18b23d2b0c33bf2f9d713c5d4e92be69dfd5ca7b0a50bcce6c91bf4c1bd34958ad164d69cf913fbd39d54c9c19f03eef7c334b089eb4cd0d2ff24a3ae913cc3f7a51496d2b74f79870cc802c1000601a6010bc502ac008205a7818d830485e091af03b58fd3c50311fc9336e31b000a3701069a029c040006370117ce93f3016ab50c990303008903036bcff1ad05d6aef8c101f28fd2eb030fe5f4359623000a09ec010489028c0082030307000583d4b8d96aee81f905cacfbab701b1e983d709c3d99baf06d8c5bdf33ba3819d0396c8b3e506c8d792ff08cd9398f509a3fcc5c70b5fa90bf644000704fe018cfda6fb02bdc3bfcf019ecff0f74f9689cb03dbc3ee8f038c8a86e301ed96b88b019ddcd0df04f8d0fcb704a997958b038aa3c6b302bae9df8705c797c3cb04f7dddc9f03d8ea8dc70389b0a69b05eebae795059f80ffe904808db19103b0d3c9e523b2c58905edc7c6fd04ced3f8a503ff9a90f901c0bfd3b17185ec8505ebe186cd059ca79fa1028f869ac501bfccb39920d8e4c105eaede6b50597e6fea904c8ad96fd03a9b9c8a502d9ffe0f905e6adc5bd0596f3de9103f8808fb903a8c6a88d69ebeac51ab2839905958d9de104c5d3b6b501b8b2b1d968f8caad05e3d3e4f5059499fdc901dfd5d5a301909bedf7068af788bf05bbbda19302ae9c9cb701dee2b58b3feee6b3068a83e8a703cba9aadf02fbefc3b301dcfbf4db018dc28daf0499eff1f303cab68ac702abc2bbef01dc88d4c304c19395bd03f1d9ae9102d2e5dfb90283abf88d058fd9dcd104c09ff5a503a1aca6cd02d1f2bfa105b6fd809b04e7c398ef03c8cfca9702f995e2eb05dea0a3e5058ee6bcb901daa294934f0e938f33fe038800080d890104a094ada7c744f9d9f4c304cadccfb6bb6fc1fc83b7059fed93d4a301c4d2c0a19f05cab5b5e39701ef9ae2b09301cdb8d6d107e2cb81cbcd2c95dae5c5088d93a3dac10181a69f83ad08e2a3e7f8a901abeec192a1098cec8a879d0380d7ebdce50ae1d5b4d1e103aba08debd90b8c9dd6e0d50480b0d289c12595fed6bd04aaf8f498b54fdea0e5b10a9ea993b3ef06c38ec080eb0ac8f1b5c2e306edd6e28fdf0b9e81f9e0cb07c2e7a6adc70cb1ffc7bf07edafc8bcbb05ffe29ee2f902a4c7cbaff506aaaac0f1ed02cf8fedbee961c2c3e5a708c2c08cdaa306d4f2e380e12759b20bce01e70007048001e887a39701d195b3d345dcbbf1030da2c232cd1300080486011397bcf787ed11c9989490b90eaccecea1d10cdea9ebaa9d04d6f1fcd5990388cd99dde522cebd89d89d218098a6e0e90ab895bdd99108e9f0dae1dd05cda794f2f503ff82b1fbc11eda83f98fdd1d8bdf9698a919ef95d0a9c118a0f0edb28d0688c1e181e304ba9cfe8aaf019dd3b89bc722b1e88b8db31aaab09cb8af18dc8bb9c0fb15bfc1f3d29313f19d90dadf208bd3ddbca71ebdaefac4f31ba0e5b4d68b19d2c0d1ded711cb88e389d30ffce480929f0ce09abaa3b70b91f5d7ac830ecd84eadeef0cfee087e7bb09e296c1f8d30893f1df819f0cb9f0ac9b21a0cec39e871e8484fdaf9f1cb5e09ab7eb05edddb1b093049fb8ceb8df0182ef88c9f7229783dbbbe31a8fcbece6df18c1a789efab15a4ddc480c313d6b8e1898f01be89d4d8e522d29ea7cad11fb5d4e1dbe91de7affee4b515dff8908fb11491d3ad97fd10f589e7a9950fa6e584b1e11bc19bd193a919f2f6ee9bf516d6ada8ad8d158888c5b5d90d80d0d6e0d50bb2abf3e9a10895e2adfab906c7bdcb83851791c7f4bbfb15c3a391c4c712a6d9cbd5df10d8b4e8deab08d0fcfa89a70782d89791f303e68ed1a38b0297e9eeabd712e1f497e4cd1193cfb4ed990df785eefeb10ca8e18c86fd1cf2ebb5bff31ba4c6d2c8bf098c97c698954f56d60bc603de0006048a01038a0286008264cad5c904e1fcefed03d3eec8af030ceee432ac03031c000606fa0103030303070016aca7c9ddcb10a3cf87febf04929e84c0a721f5d19b9e9b03ca96d2c2df21adc9e9a0d3159c98e5e2bb0f93c0a483af01f280bcca871fd5b3d3a7fb13c482cfe9e30dbbaa8e8ad712fbfb9dec9b0cf3a2dc8d8f61f1d8cef71ec5a4efaceb1bc0f8cebda515b8a08cde9909a6ef89a081039e96c7c0f508dee7d7a2b902d68f95c3ad1ab0e9eac29514a891a8e3890786d1c1a9e17df8ffcad518d8d3d4c9bd12cffb92eab11890cca2cbf51287f3e0ece905f6c2ddaed123d9f5f48cc501fe8effbfd91fe1c2969dcd13d09192dfb50dc7b8d180a9138889e0e1ed0cffb19f82e16e809bc4c91ed1b3b2a2bd11aff3cae9950ba79b898a892381f5de88f11cf99d9ca9e522b9eeac8ba91cb195eaac9d109fe4e6ee850a978ca58ef90792e0849fb3018a87c2c0a718e4e297bf8f12dc89d5e083189cdae5c1c7129482a3e2bb0682d1a0a4a323e684b7829716c4c4cfc8ef10bbec8de9e304aabb8aabcb228deea189bf03e2b3d8ae8321c5e6ef8bf715b4b5ebcddf0fabdda9eed30ca7b188ff8d069ed8c7a0811df9b39c9ee917f0dadabfdd1db1abeaa1a117a8d3a8c2950b97a2a583fd058ec9e3a4f1028a9dc2b5ab1fedd0d9939f13dc9fd5d5870dd3c793f5fb0acf9af386b504c6c2b1a7a901c29690b7e34f4ebd0baf03020089030302ca0281008201e5bbddf179a7ce8d05bace97e504ceba888131d5b98d05df9092c90486e7f381039ad3e39d03e3d7d8e502f7c3c981019f9ba9b9338799d502aff1b48101c3dda49d068583edf50598efde9104e2e5d69f03f6d1c6bb029ea9a6f301b295978f03aeffb1bb02c2eba1d76ac3828f0697fddbcb47b2e7f305f4edc1af049cc5a1e703b0b1928305ad9bacaf04c1879ccb02e8defd8301fccaed9f04c3eadddb03d7d6cdf701ffaeaeaf01939a9ecb039084b8f702a3f0a9934bc889cb05f982e38728b7efaf05d5f2c8eb03fdcaa9a30391b699bf058ea0b3eb04a28ca48702c9e484bf01ddcff4db01a7c5ece93bb1dd8504fcd8a6dd0490c496f9068daeb1a505a19aa1c103c8f281f902dcddf29503a5e1e7dd02b9cdd7f961a5b8b1068ee091ed01f1fbc2f90185e7b39505c78dfced04daf9ed8904a4efe59703b8dbd5b301e0b3b5eb749fa68702f189c0b30284f5b0cf2ccd918705da87eac305a3fde2d104b7e9d2ed02dfc1b3a501f3ada3c101bda39bcf518f8beb1b8583f94f0bd39431ca0302008906f6002b0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block27 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block26 (.nil))
      23 1251 0x3030dbb07ec060005330106220182030305eca6888901cfa9cfed02cdd2e8af030ddee9478118000c3a0112c505890400083a0117c00fe6008203031e8d05840082038cc0f1af38c7b3eb029bb289d9030fbc8b44f422000d3a01df04a50300063a01030325f70caa0082030321ff04a6008205afe18dcd4480e7e104a7dfbe8b0311bb8f42fe24000a02f801030313c403e2008203030700519decb34e998087488fa7af458abb8335f29da732edb0fb2ce3d8a329deebf75190fb8f4e8c8ee34882b68b44fdc9df35e5ac8332e0bfd72cd6e6ff29d1fad3518ac2bd4e85d69147fbfdb944f7918d35def3b132da87852cd0aead29cbc28150fdd1994df8e4ed47ef8c9544ea9fe935d2828d32cd95e12cc3bd8929bed0dd50e3eed14ddf82a547d5a9cd44d0bda135b89fc532b3b3992ca9dac129a4ee9550d6fdad4dd2918147c8b8a944c3cbfd35abaea132a6c1f52c9ce99d2997fcf150d0c4db4dcbd8af47c1ffd744bd93ab35a4f5cf32a089a32c96b0cb2991c49f50c3d3b74dbee78b47b58eb344b0a287359884ab329397ff2c89bfa72984d2fb50bd9ae54db8aeb947aed5e144a9e9b53591cbd9328cdfad2c8386d528fe9aa950b6e2934db1f5e747a89d8f44a3b0e319e5fccd16e190a13e99d88b4f0186b90e9e03020089030326a60396008204dae3d9f70282aaddb3568e9f910313fabb3e8702ee000a05b50118b1eca5010183da0e820a000605b5010585b6e0fd04bbffff8903a992bba102dfdbd9ad068a98d98905c0e1f79504adf4b3ad03e4bdd1b901fa8de08101b0d6fe8d1de9baa505ee81c1d102feefd88d02b5b8f69901a2cbb2b15994d0bd03c1a0d49302f7e9f29f01e4fcaeb7019bc5ccc304c682cc9f03fccbeaab02e9dea6c302a0a7c4cf35f7d39706868fdac304f3a296db04a9ebb4e701bad9cba371a2e9af05f8848ee705aecdacf338f4babf06898cc1eb04f69efe8304ace89c8f01bdd6b2cb749fd0d705fb80f68f05b1ca949b03c79aa2e302fde3c0ef01eaf5fd8701a1bf9b9304cbfc9aef0482c5b8fb02efd7f59302a6a1939f058ead96f504c4f6b58103b288f19902e8d28fa506938f8f8105c9d8ad8d04b6eae9a503edb487b102838495f901b9cdb48526dff09d05f6f7f7c90387e68e8502beafac9101abc1e8a9628b86b503ca978a8b0380e0a89701edf2e4af01a4bc82bb04cef982970485c2a0a302f2d4dcbb02a99dfac70591a9fe9d04c7f39ca903b585d8c102ebcef6cd05d3dafaa3058aa498af01d8e1b2e54f13c6b23d8d0302038b00080292010181dad2abb104e2eee3c4f50485f5d1cb9d07e789e2e4e101ef8a9bde9505d09eacf7d904f3a59afe813597f7eae506b5b2dacdf701f7a5b7badb019aaca5c18304fbc0b6dac707a2e2a480db02e4d580edbf0287dbeef3e705e8f0808dab5ea082b9c304bfb493d38703e2bb81d9af07c3cf92f2f301cbcfcbeca705ace3dd85eb04cfeacb8c9311dda7f8f70691f88adc8901d3eae7c8ed76f1d5cf9504d885e6e8d906ffa7d48eed02c19ab0fbd101e4a19f81f905c5b5b09bbd03a6aeded1ef0787c2efebb306aac9ddf1db01ecbcbadebf07ecd79dc1d103aec9faaeb5018fc3a8e4e72748d50dda0302008900000303019f89dfe101b5c6a5e504cdcbfdb70313f99b3be00288000a2f0102b6c6b9010189850dce03030089030301e1a6c1db04a686d8a705c8b6e3cd0314abe03ba90303008929002b0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block28 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block24 (.cons rankNinePacked7V6component_49Block23 (.cons rankNinePacked7V6component_49Block27 (.nil))))
      25 1599 0x303020008039f0113acb3e2c302a995ce8b13b3bbf1d302b09ddd9b13c1cc8ff302beadfbbb13c8d49f8302c5b68acb13ebfcead302e8ded69b13f384f9e302efe6e5ab148195988302fdf783cb14889da7930384ff92db07a7c8dbcd0fecdbedb107aed0eadd0ff3e3fcc107bce188fd1081f49ae107c3e9988d1088fca9f107e791e3dd10aca4f5c107ee99f2ed10b3ad84d107fcaa918d10c1bda2f10883b2a09d10c8c5b28108e6a3f3fd11abb785e108edac838d11b2bf94f108fbbca1ad11c0cfb3910982c4b0bd11c7d7c2a109a5ecfc8d11eb808df109acf58b9d11f2889d8109bb85a9bd128098bba109c28db8cd1287a0cab116a9ea93a305a6cbfeeb16b0f2a2b305add48dfb16bf82c0d305bbe4ac9b16c68acfe305c2ecbbab16e9b39bb305e69586fb16f0bbaac305ed9d968b16fecbc8e305fbadb4ab1785d3d7f30682b5c3bb0aa4ff8cad12ea929e910aac879bbd12f19aada10aba97b9dd12ffaacbc10ac19fc8ed1386b2dad117a8fca3c306a5de8f8b17b084b2d306ace69e9b0acfafe78d1394c2f8f117b78cc1e34f019d9c09ec03e703020089030306000303060008ccd7a4ea9902b391a6b99504aba3cd898d0cbcfbf28a890a93dac0f8f503fa94c2c7f105f2a6e997e90e83ff8e98e50da1e0f996ad07889afae5a90980ada1b5a102e6e7a3849d3dc5f1f38908cf9e96f4850ac7b0bdc3fd04adeabf92f901a187bffab709b2dfe4fbb30baaf28bcbab0591ac8d9aa702e88adc89930af9e3818a8f0cf1f5a7da8706d8afa9a98305f69194a6cb0e87e9b9a7c701d4ddbcc5bf09e6b5e1c6bb07bd94b0b5a701a3ceb284a3039be0d8d49b0badb8fdd597758699ccf30986debecdef0afef0e59de704e5aae6ece302bc89b5dbcf0acde1dadccb0cc5f481acc306acae82fbbf05ca8fedf9870ddbe892fa8301a8dc9697fb09bab4bb98f70791938a87e377cd8bd6df02efdfb2a6d70b81b7d7a7d307f4d4d88f9101db8ed9de8d03d3a180ae850be4f9a5af8109bbd7f49ded03a291f5ece9059aa49cbce10dabfcc1bddd0cc9deacbba506b098ae8aa108a8aad4da99028ee4d6a9950e90e1c8ca8107f79bca98fd09efadf0e8f503d5e7f2b7f14984f39faf08dadd98a0ab0ad2efbef0a304b9a9c0bf9f0290888fae8b0aa1e0b4af870c99f2dafeff0680acdccdfb02f3c9ddb5b90b85a282b6b50cfdb4a986ad06e3eeaad5a903d78babbce70be8e3d0bde308dc80d1a5a14f02e2a54ed806fb000a05cf01051601050101084101108f08890400080c0113f305d5040008350124d00dad0082030301d1a2a29f049f9793fb05c691cce90311dbf644a11d000d3a01cc03e60300083a0133fa08ed0082030324d703e3008205b9f3c8c948ada5cd04a998fdaf031394f5429f030324000804c401030316d40400061401070003033fd106e700820303278203ac00820303030301e690caaae48501afefca87fcd143adc9c2ade90d8cc99fc6b501a888d2f5b9b171e7d2d2d1fd05a5d28d839502f9a5dcee93e12bf8e48ae489039ff8eeebf4d502b3b6eea6a5ed01fd95ee83beb9039891f7d9b1b502e1f0f7b6ca8101f5aef6f0fb9901bf8df6ce93e502f98dfbfedc8b02c2ecfbdbf4d701d6aafb96a5ef01a089faf3bebb02bb8684c9b1b70284e584a6ca830198a383e0fb9b628283be93e701bef695dedc8f0188d595bbf4db1c9394f6a5f30390939fd7b6bf0180ee9ea9b1bb4acd9e86ca870388aca8c4f39f02d28ba8a28beb01f4e7d4a2d49701bec6d3ffece35284d3ba9dfb1be3d397b6c701b6dfdceda9c30180bedccac28f13fcdc84f3a70387fce6e683f33acfee82d49b04aeeddfece702c28df89e95ff028becf7fbaecb03a6e981d1a1c702f0c881aeba9302848680e8ebab01cde580c683f70387e585f6cc9d02d1c485d3e4e901e582858e968101aee184ebaecd02c9dd8ec1a1c90293bc8e9eba9501a6fa8dd8ebad70d98db683f901cdcd9fd6cca10197ac9fb3e4ed2aea9eee9685039eeaa9cfa6d1018fc5a8a1a1cd59a4a7feba99039783b2bce3b102e0e2b299fbfd70c1acc6cca33aa0aca3e4ef02f7ffb6e28e8702c1deb6bfa6d332b9b591a1cf03a6b9bff2b29b02b9f7bface3b30283d6bf89fbff13b5b9b6cca50387b5c497dcf1029af3c3d28e8901e4d2c3afa6d5039ed2c8dfeefb02e8b1c8bd87c77890c2e9d7ed4f13d3d040b20302008904b4002f0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block29 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],141,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 297 0x3030703000704010602960103030003000f02a2010a02880106000abcc8fdbf910dd8e6f8a5f51491a2edf3bd038ea0cedda1139bb6b4df950298b495c8f908d0f08b96c10bed8e85fda503abccf6b29706c7eaf198fb0d80a6e6e6c3109cc4e1cda70c8abaadd29b0fa6d8a8b8ff01bff48489c704dc91fef0ab09a8f58295a30cc592fcfc8712fdcef2c9cf01faccd3b3b31287e2b9b5a70184e09a9f8b07bd9c8fecd30ad9ba8ad3b70297f8fb88a905b496f5ef8d0becd2ebbcd50f88f0e6a3b90af6e6b2a8ad0e9384ad8f912ca088dfd903c8be83c6bd0fa69d8df8af12c2bb88df9304dbd6e4afdb07f7f4df96bf13d5d3e9c8b102d2d1cab2950eb0b0d4e487273a9908db0302008901f4000710010301000a100103030700010400810800110101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block30 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨137,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 70 0x30303036783e391010d81bd2c830e000c16011bb1de8f010bfd8f2ac30303008900000000030314000610010516010908010303000003030700010400810c001b0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block31 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 459 0x501c701b2e88abf6393ccdb01c3eba4d37496e6ef01e5f1d8fb01969d9b9701f6f4f38f01a7a0b5ab01ffb6c09901afe282b510b986ed01c0e59cc932bfbb9501e2ebd0f143c2d5a901f3eeeb850198d2d88d48fe9aa901a9d5f2a15a81b4bd01cbdca6c97c87e8e501dcdfc0dd018d8b82f901e5a18de70195ccd08301f6a4a7fb01a6cfea9718aa88e301c8d69ebf29ada2f701d9d9b8d331eef08101e29b85dd42f28a9501f39e9ff14bb3d79f01fbdfecfb53f5a4a9270ee6a92dad01ba000701c3010601df01f4b1acc50191ceaff901cc898aa169a68dd57bb8c5d918d5c98d5390a3b501f0adfaa901befcbc835c99bfb70196d499df33f19d934683d59701e3a1ac8b1ddbb2f301baf989e75492daff01f1b0b1f32beab8db01c9888fcf01db9ac7d378b7cb8701b2f2a5af508fa8e31eddeabd01bbfbc1b101f6b69bd90193d39f8d01a5e5d7914382dac57dbdb4ed1adab8a101e9a9cdbb0186c6d0ef01c181ab975e9eaecb2cecf0a501ca8ac7990198d988f3270dcde12d83030201b8000a16012e9dcaed010cc3ab2bbe0a000a2201062401030301ad01a8008244aae8a5010b81cf2aaf0303008900000019000d08010303070003030000010400810c00210101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_49Block32 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 1309 0x1abd8dc0b309e5ddefdf04cbc59eb71088dc9de31191c1fabf3a92a9eb17b4c0a8c306dd90d7ef0cbbdc97c517f8f396f112dedac5c90287aaf4f5039090d1d10ecda7d0fd09b38effd514f0a5ff810ccdc095e9188ad7959512f0bec3ed02998ef39903a1f4cff50edf8bcfa109c4f2fdf9158289fda51ae0d5bcfb0a89a5eca704ef8d9aff10aca49aab11b589f7875ddaa6b317d888a58b0780d8d4b70cdfa4948d189cbb93b91382a2c29102aaf2f1bd0889beb19313c6d5b0bf19a5a0f095276d8f0ae701c6000701e501c301c000822e96cc8f011099a82f8d0f000801e60102b7ea9a91068c9fd9f50db58ad9bd1189c099a105f799909509cbcecff910f4b9cfc114c8ef8fa507d6f0cb970baba68afb12d4918ac316a8c6caa70b969fc19b0eead580ff1693c080c719e7f5c0ab1294fdada315e9b2ed871d929deccf03aea0e4b315d4aca3a719a8e1e38b03999a9ad306edcfdab717b483dea91b88b99e8d04f8f1d5d508cda795b91af3b2d4ad018fb5cc9108b8a0cbd90c8cd68bbd1cd38a8faf02ef8d87930a97f886db0decadc6bf7aaf82b104cee4c295159598c6872766eb0ac801c700065b01029b01ba008201ab9cbc85010fa1fe2e8811000902c101ecf6a3e70bf7b4e0d70b80c8e7f906a4cff4e90c8191f8910cc1b6c09d06aead8ca30480b0d2db0ad3decee10c8aef8fcb08a5e295990b5ec70abe3b000701e601f301b8008275989fa7010e84cf2ddd0f000801e7010dc1b5a4f506f6e084e919e1bffcd11396eadcc512a1caf4890bd6f5d3fd1ec1d5cbe517f780abd904d1d0bfd31e8785d7c710f1db97af0aa785f7a309b1e68ee702e790eedb15d1f0e6c30f879bc6b712f291ad8f0ca7bc8d831f929c84eb18c7c6e4df17d2a6fca31187d1dc9703f2a79bff1da7dcb3f30a82acc7ed03b7d7a7e116a2b79fc90fd7e1ffbd0ee2c297810897ecf6f51b82cceedd14b7f7ced10192c7e2cb1ac7fcfabf0db2d2baa706e7fd9a9b13c2d7e6950cf882c68919d2dd92832757850a9101c80007029001d501b0008201a2cb93f9010cf5eb2c95100009028f0103030307000cb3d9f3c1ad08c590bf818167fdd680a90cdfeccedffd099db5f5bea105aeecc0fdf50db892859d9d09c9c8d0dcf10fc5c08d8cdb0bd6f6d8ccaf03f9e3efcbd70b9abb8bab0caf9c8f89cf08c0d2dac9a363bff1c8cb0cdbaeeaa89f0682d49383b702948adec38b0a9db0a2e2b306aee6eea28702ecb09580ab0ee49f8ddfff07878ca4dfa70398c2f09efb0994baaccee505a5f0f88eb90daf96bcade109c0cd87edb505fe96aecbd9028fccfa8bad0a98f2beaad506aaa989eaa90ca6a0c69a9308b7d791d9e75ac4a8d98f0cd2b3a1b8e302e7f2b0c8cd0edfe1a9a8a104f5a0b8b88b274cc309ef03020089030301b501ab008230a889d1010bae822b8303030089000000000398beecd49306b6e6bbbabf0cf3b5d987971091dda7edc30ff684b8ad9f02e18d8dd3cb099ddcaba0a30cbc83fa86cf05f1c8a4d9e5098feff3c0910fccbf918ce902b7c7e6b395029beef6f2f105ba96c5d99d0bf6e5e3a5f50f958db28ca10ba3db94e5890ec282e3cbb504cbb387d88d07e9dad6beb907ce81e6fe950aeca9b5e4c175d9d9f199049481a8d7c50dfce4cceadb67eda2918707a4bcbfdddf0ac2e48ec48b0aa78b9f83e70dc5b2edea9303cee391f6eb06ed8ae0dd9722cf8bb0ad03c0f6da96d909fdc5f7e3b10d9bedc6c9dd06d1b1f19cf309efd9c0839f03a59dead6b52747f809d803020089010500810482000a08010303070003030000010300810c00250101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block33 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨109,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 1928 0x5afc3f09d03a7c2f7ed01c0c28ec30ab8c4e1b307acc3aceb04e2c296af03bdc1cb9102b9c18ef90194c0c3db31c096c910c087c30b6e960ba93a000701e401e201d1008201e1e5a49d0110ada731ae10000801e4010eaadfd7c71797a8bfb30db0b192fb169cf9fae70bbbd489e314a89cf1cf0ac1a5c59713adeead830a848ea2f112f0d78add0989dfdea511f6a8c691079582d58d1081cbbcf9069ad490c10f879cf8ad01b6ebb9c50aa3b4a1b13cbcf4f909a985dce51a87e8e7f107b4a8d3cd198dbaa3a506b9fa8f8118d0a380ff05fce2ecdb17d5f4bcb30582b4a88f15e197b39b038dd79ef714e6e8eecf0293a8daab14a9d1cca901d691b88513afa387dd5be2f3b912f28be5b71ecbd19312b4f4c3912765b50af801c5000603b50102a701c7008201ecb4bac3010f86fa2fd611000708b2010508be0107001d9695cb9b3695838dbf119fa899972a9e95dbbb50a583adff12b0baf7b344ae95fbfb06b9cdc5af08dbf381e721dae0c48b53d8bbc8d315e3f392873beae0e4cb54e9cea6ef2ff3f3b2c748f2e0f4eb29f8bcd9c542f7aa9be91e81cfa7c13780bce9e50693f4c3b91f92e285dd5190bd8aa5139bf4d3d915be9a90912ebd87d2b509c7acde8d22c69aa0b148cd87f2f50ad8bfbca93cd69ac0f155d588839543bd8af69905c8c2bfcd37c69dc49550c58b86b91fd8c2e08d38d7b0a2b113e1d5ae892ce0c2f0ad2f82e8ace54881d5ef89238bfafae13c8ae8bd850b9ea096d9249d8dd8fd569ae8ddc518a6a0a6f9509fb284c312aae9cdf744a8c4d2bf06b3fc9bf32cbae9eeb745b9d7b0db20c3fcbcb339c2e9fed73be58fbb8f54e3fcfdb32feea2898b48ed8fcbaf1880c7a58330ffb4e7a70c89d9f2ff2588c7b5a3068ea399fd1f8d90dca1518aebe0e91396a3aa9d399d90fce1529bfebf852da6a3cadd46a5918d8127aaecf1db40a9dab3ff1bb3ffbfd734b2ed81fb15b8c8e6d52eb7b6a8f90fbd928dd34f59950ad30392000704fd01ed01c10082030334a6c999ad5beeceb38101aafed8e6a901d2c6ddfffd01bcaeb09fa107f5edd7f55785f88b9d7ecdfda4f10192b1fff1db01b9fa858baf2d89c7ddd754d1ccf7ab3eb99f96cf6681a4b0a301b591aee3cb58ec9c9f72c8a5c1b7019a90aadb8b0d9fedadb334e7f2c7871ecfc4e6ab4697c9ffff0195a7d4b3a701bcefd9ccfb01d0d3dc99e51c9b99d2b96baba485e10192f3a99fb57cdafbbed901a4a380d8ad17b2c3aad53efac8c4a952decb91937aa6d0aae701c9b6dade8f14fe9896e328e29ae3cd50aa9ffda1648ea2ca8b270d9e902eb901dc000a07d10147f5c0ba952191eca5c12de4ae98b90780da83e553dbf3f1a12cf89fdccd39cae1cfc512e78dbaf1118ef0c39944c586cae55197c8bddd2ab3f4a9891cf5a3faa550abba81f102e491d8c9369aa7e0954ff5b2e3fb2991decfa735e4a0c29f0f80ccadcb01c1fbfee734f89286b341cad3f9ab1ae6ffe4d7198ee2ecff4cc4f8f4cb5997bae7c332b3e6d2ef24f596a48b58abacabd70ae48482af3e9a9a89fb05dbad9ba73991c3a2f345e48595eb1f80b1819711c1e0d2b344f7f6d9ff51cab8ccf72ae6e4b8a3298ec7c0cb02aaf3abf70efdb59eef42b3cba6bb34f4faf7d70e91a6e3831ae3e8d5fb4e99feddc70ddb9fc58d4191b5ccd94de3f7bfd12780a3aafd19c1d2fc994cf7e983e559caaaf6dd32e6d6e289318eb9eab10aaae5d5dd16fda7c8d54ab3bdd0a13cf4eda1bd1691998ce922e3daffe15699f187ad15db91eef34991a7f6bf55e3e9e9b72f8095d4e321c1c5a5ff54f7dbadcb07b0b384a33ae6c98bef54c1d48fd52dddfffb813ab0c1edf913ccedd9a52da7f8dd8b06c4a4c8b7209fafcc9d4f53e90aba03020089030301d901bc008201f7c28bf5010cb8d72dca03a7000a290101c001b600820600062101030301ba01b6008201f9bea89b010af8832c9f03030089000019000501ff010504010303000008f4d1fccfa310a088d58c8f0ea0f0cdffa704f6a1eeb5d308a3a8b8d8ef0fcedf9195db0dcfc78a88f304a4f8aabf9f07fad3d6ddd50fa68aaf9ac10da6f2a88dd903fca3c8c48507a9aa92e7a10ed4e0eba48d0cd5c8e497a503aafa84cdd10686d78afab90db28de3b7a50bb2f5dcaabd0288a6fce0e905b5adc784850ce0e49fc0f10ae1cc98b48901b6fdb8eab5058cd8e588eb0cb88fbdc5d70ab8f7b6b8ef018ea8d6ef9b04bbafa192b70be6e5f9cfa309e7cdf2c2bb3cff92f8e70492dabf979d0bbe9197d48909bef990c7a114aab0fdcd03ea85dd9c830b95bcb5d8ef0eeb97e1f7a5273c8109ce01f1000601f601030307000caeb4b4fcc50bec9ab692f90ae7e6b8bfe10aa5ccb9d69507dacabfc6990798b0c0dccd0693fcc389b505d1e2c49fe905b0d5c4eb8304eebbc681b703ea87c8ae9f03a7edc9c4d35cebcfb4d71ad1d0cb8b10aea3a0c1f30fec89a1d8a708cd9db291ff088b83b3a8b30786cfb5d59b06c4b5b6ebcf03f9b3bcdbd303b799bdf28702b2e5c09eef01f0cbc1b5a301cfbec280bd018da4c396f108f0c5c3d910dedc94a48d0e93da9a94910dd1c09baac50ccd8c9dd7ad0c8af29eede10be9e59fb8fb0ba7cba0cfaf0aa397a2fc9709e0fda492cb09bff0a4dde508fdd6a5f49908dcc9a6bfb32736ab09bb0302008901f4002b0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block34 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],111,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block32 (.cons rankNinePacked7V6component_49Block31 (.cons rankNinePacked7V6component_49Block30 (.cons rankNinePacked7V6component_49Block29 (.nil)))))
      24 287 0x8b5d9c5afb5039880dfca8902e4f8ebb3c107cfc9dd82a501cbe18eefe906b6b280becd0683aa8ca88565d1a6c2d9089f8ecb84930381b5e59ee702ceadf1889f07b8fee2d78301b59694c4c7069fe78693ab05ecdf91fce34f86ac97b707f1f8d6adcf02d49ff0c8a302a197fcb1db078be8ee80bf0188809fee8305f2d191bce705bfc99da69f21f0b7c0f307dbaddc82ad02bdd4f69d81028acd8286b906f59df3d59d71b5a5c2e105dc869791c505a8fea2fafd0ba5bd95d107c4e2e1d78b02a789fbf1df01f48287db9706ded2f9a9fb048fe6c6b7a508fab7b8868906abcb8593b327169f04e202e9030200890303060001f4000701010306020005230103030200070c010908010303000003030700010400810c002b0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block35 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨103,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 1731 0x7828aefff03ebb8c3ef06a19efce1038accd0d108dbee8db904dfc796a507fb829a9b06afd9849309cb948889039986d88307ffeaf2810b74cb0bd33c000601e70103b501de0082019fb4a6bf0111a79f32100009059b0115e4c78dbd0ced9394d114feb3e0b90c86ffe7cd13b28d86b10abad98dc512cbf9d9ad09d4c5e0c10598ebe48b16a1c0a8df04b2d8b78715bbacfbdb02e6b1dcff13ef86a1d302809eaffb1388f2f4cf1881c68ca70f8a9293bb179bb2dfa30ea3fee6b715cf8c859b0cd7d88caf14e8f8d8970bf1c4dfab07b5eae2f518bebfa7c906cfd7b5f117d8abfac50583b0dbe9168c85a0bd049d9daee515a5f1f3b910ea97f78307f2e3fe97108484c9ff078cd0d19302d0f6d4dd13d9cb99b10f9df19cfb276ba90ba001c8000703b401de01d3008201b789aea1010ff79a318610000703b4010506ec01070009dff482b94cc39e83f52de0c1c9ed1eaf93ace923cd84ba95149bd69d9147cdd281c9389ca3e4c50592cd8b8d47f5f78cc929939ad2c119e1ecb5bd1effddc2e90fceafa5e54380ab8a9d33cefced992bf6a5ded71cc4f7c1d34ff6f3a68b40c5c5898745e3b696b336b287f9af17cfabbfa7089dfda2a327a8fee7ab17f7d0caa74ba9ccaedf3bf89e91db41968f9f8731e4e18283138284c7fb03d0d6aaf71e8eb0f8d30edd82dbcf428efec08732ddd0a38337fbc1b0af28ca9393ab09e7b6d9a34ccae0dadf19c18a81a70a8fdbe4a33dc1d7c8db2e90a9abd733ae9ab98323fcec9bff059a8fe1f747fdb9e3b340a4e2d4f130f3b4b7ed1290d7fde502dfa9e0e107fd9aee8d4ae0c4efc92bfde8b5c11cccba98bd3bd7bbddc52ca68dc0c10dc3b186b950a6db87f503aff3f6e146939df89d27b0c1be9517ff93a19110a6bc92cf758df5cb34a789da8324f5dbbcff2a93cccaab1ae29eada74e949a91df3ee2ebf4db378a94e69927d8e6c99508f68a8f8d4bd9b490c94480dd828734cfaee5832cf6d7d6c14f5ead0afb0391000603ac01028f01cb008201a3fafff9010e80e82fe311000803ac01089daab28742a2be8b46b09a81933ed5928d97188deac9ab10b2e2d5af7cd2edb74ec5d2a4bb37eeeaf7f33093e383f720ddd39bff1982cba88347dfab8f974084a39b9b30ce93b3a328f38bbfa72585c7c5a91daabfd1ad0df4afe9b50699a7f5b934f687dccd2d9affe8d11de4f080d91689e88cdd54d7888b954cfc8097993dc5f0afa135eae8bba50fa3c0f7b907c8b983bd4db6b0c6c545dba8d2c909b1fac0ed01d6f2ccf147c4ea8ff93fe9e29bfd19a2bad89111c7b2e4950291a2fc9d4fdaa2b3a13983bb86d931a8b392dd21f2a3aae51a979bb6e948f3fb9dfd4198f3aa8131e2e3c2892a87dbce8d269a97d48f1ebf8fe0930f88fff89b07adf8849f368ad7ebb32eafcff7b71ef9c08fbf179eb89bc347d0eefb4e90d0a5ff3edac0be8736ffb8ca8b10b891869f08dd8992a34ecb80d5ab46eff8e1af4382b4e7b13ba7acf3b52bf19d8bbd24969597c152f2f4fed54b97ed8ad93be1dda2e13486d5aee5309991b4e728be89c0eb1987f9d8f311acf1e4f70dbfadeaf905e4a5f6fd01f6e1fcff4f58da0ae103020089030301f601c6008201b3f4fac7010d95bb2ef203a4000a290101d601bf00820600062101030301cf01c0008201a28edde9010bc9ca2dc203030089000019000501ff01050401030300007c86f8b0c10cb8edc2ebe503ef96e6e6ad0fabfdb1a1d109d5b6c3d28505b0cb95cfa90cc8c6b287f108a3db8485950691a5ad83e701ecb9ff818b0984b59bb9d304dfc9edb6f70eead4f8a5ab0ac5e9caa2cf01fc92ee9d970db8f9b8d8bb5a909decb30c96f6e8a7d703cda08ca29f0f8a86d6ddc309b3bfe98df7058ed4bb8b9b0ca6cfd7c3e30881e4a9c18705efaed2bfd901cac3a4bcfd08e2bec0f5c504bdd392f2e90ec8de9de19d0aa3f2efdec101da9c93d9890d9782de94ad0b84cd8792ff06dfe1d990a30df7dcf5c8eb09d2f1c7c68f07c0bbf0c4e1039bd0c2c28501899aebc0d7273fc109f101f1000601f7010303070008bbc192cdf709c7f89990b30be0e6a695ab0ced9dacd7e7028baba6ec930397e2adaecf05b0d0bab3c706bd87c0f6830783a38497a1088fda8ad9dd0aa8c897ded50bb4ff9ea191538d98b5bd01dfc49ef7f903f8b2abfcf10584e9b2bfad0492e6e7a9f5059f9dedecb107b88bfaf1a908c4c381b3e50e82d6a280910f8f8da8c2cd0187f68f8fc50294ad95d28102dac8d8f39f03e6ffdfb5db05ffedecbad3078ca4f2fd8f0ccab893c9bb0dd6ef9a8bf70fefdda790ef5c8f879bab01a2aacabcc902aee1d0ff8504c7cfde83fd05d486e4c6b9069aa2a7e7d707a6d9aeaa9307ecf4f1cbb12739c109de0302008900000103008101fb00290101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block36 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block34 (.cons rankNinePacked7V6component_49Block33 (.cons rankNinePacked7V6component_49Block35 (.nil))))
      15 2040 0x3030303070008d0939edee506e88188fa990397dcddb18101afcac7ccb5019ef2cfe7b908aee3af94ed04debf83cbd502f6acede7890282a3e2f4e31a91cd909705c1f096d8ff03d9de80f4b303c986898fb701e0f3f3aaeb0788d2bcf3d305a0c0a78f8706d6cad5c4df04eeb8bfe093019e949496fb08ae84f3c4af089dacfbdfb306b59ae5fae702e4f6bab1cf7ce4a4cd8308db99dadd0798cbf9889103c8a7cdbef901e095b7daad01cfbdbff5b108dfae9fa2e5058f89f3d9cd03a6f7ddf58102b2eed382db4adcbd9e8f05f2bb86e6f7048aa8f182ab03969fe6908501ae8dd0abb93a84c5b9932763ab0d9301f0000805cb0118ad029c008253c085a9011880b239ac10000a069c010880a2fda3d3f3039ea1b8b9d99f01f1809de890f705a5e0c880c3a305fffebcf5e4ff019dfcf88beaab0887bdccbccf8303a5bc87d2d4af74bba59dd78504a99bcfb689b102fbfab4e4c18906b0dadefcf3b5078af8d3f2959102a8f78f889abd7bd5f4b6d29504b0b69ecf84c1038aafd396b7a906bf8ffdaee9d50591eee2dda1ad2fed9df3a6d9018a8b92e8c8b504beebbd80fae10391caa2afb2b906c6aaccc7e4e50495a9ea92e7bb07ca8a94ab99e7069ce8f9d9d1bf01bae7b4efd6eb029585a9e4f8c705c9e5d3fdaaf3049cc4b9abe2cb07d1a4e3c494f705a0a4818f97cd3ea2bca59cf907a7e390d681d102c5e1cbec86fd14e0e9b789d303c9c193cfbbff0198c0b19abed5271ca505a60291000806b5010394aab88b11afb3c2ff2de5c5d8e73c80cee3db40c08fba9f0c93abe59328c9bdfafb36e4c785ef3687fffec701db9ca9bb1e91aebfa32cacb7ca9730ebf8a0db3f8781abcf18f5a6e1b72790afecab2e9df4b1e53cb8fdbcd916a7a2f2c124c2abfdb52981ecd3f9379cf5deed118b9b94d51fa6a49fc91ec9dd98a12ce4e6a39506d38bd8fd14ee94e3f119add5bab527c8dec5a901b783fb910fd28d868541e99bc5990dbcb7f08d29f2ca85f5388dd390e93ccd93e7ad08a0b092a124d6c2a88932f1cbb2fd329584abd540b08db6c91a9eb2ecb128b9bbf7a52cf8fccde93b9485d8dd1582ab8ec5239db499b92aaaf8def338c681e9e712b4a79fcf20cfb0aac3258ef1818733a9fa8bfb0d989fc1e31bb3a8ccd71ad6e1c5af28f1ead0a302e090868b10fb9990ff15bad9e7c323d5e2f2b7408bf5889f0bdf91b39312ecd5f8cd2187df83c13dbdf199a909918dc49d0dd0ce9ae11bebd7a5d538a1e9bbbd03f585e6b10b82caabeb199dd3b6df35d3e5ccc701a781f7bb08b4c6bcf516cfcfc7e91ddd948da34f6df30c980390000806b5010b9f01f0008201b4c2aa8b0115c5db359011000906dd01f68cbd010186c60c800900062801069601e9008201a1a9e5e70113fcb534a71100082701169fe6e7017ee60bde090007068c01cb01e000821b98d8cd0112e9a433930f001e07f10103030303060006ac9ab3b2f7d901eabdbac19dfd01ba97b1ecd0a505cbcea289dca929a597eee79d04badc888bf3a1048ab5ffb7a5c9089becefd4b1cd01d1b4bed491ef05e2ebaef19df305b2c5a69cd09b70e8adaaf6bf04a1d38c9ee79308b389fcbbf3970882e3f3e7a5bf03c186faf5cbe36efcbea5abfb0580b3aec2b7ff04d08da5edeaa70eb0acfc90cb03bf9b8bf0819f07d0d1fc8d8da307a0abf3b8bfcb02decefac6e5ef04e7aab2d5abf125cdb9e3d29508c8bb9a9dea9d0486dea1ac90c107b7c980a0819502f5ec87aea7b902c5c5fed9d9e106d6fceef6e5e50cc4bdf6c687049dfbae93d28b03edd5a5bf84b307ff8c95dc90b701b4d3e4dbf0d905c68ad4f8fcdd07cee68d87c2df271ade05930296000605a6010700148f95d88129a096a1dd0d8ee6ed95229fe7b6f145c1b9dfbd149f89e1993ec18af4d10d9edaf6ad1bbfa0deb530d0a1a89114bef1f3c929cff2bda506be949df11bcf94e7cd45f195fb8514cee5fce11f97a6a1cf34a8a6ebab1896f7b6e32da7f880bf0a9699e18b1fa79aaae70395eaf69f18a6ebbffb26c7b1a8833bd8b1f1df1fc782bd9734d88386f311c6a4e7bf26d7a5b19b0ac5f5fcd31fd6f6c6af35a7c7b4eb048597b6c72ea798c9ff43b89993db20a6baf4a735b7bbbe8319a68c89bb2eb78cd3973cd7d2bb9f0bb5a2bcfb35d7a3d0b304b4f3d28f27d6c5fadb3ce7c6c4b720d6978fef35e797d9cb40afd7feb90f8da8809539afa993cd088cf995a92baecbbdf540bfcc87d124ae9cd38939bf9d9ce501acb2bced16bdb386c940dfb49a810fbd849bdd32ded6c4a901bca6c6852bdea7d9bd40efa8a3990584b880871a95b8c9e344b7b9dd9b139589def736b6dc87c30594ac899f2fb6ad9cd744c7ade6b308dcbdc3a11dedbe8cfd01dc8ed8b516ed8fa29121b5cfc6ff36c6d090db418f90b5c94f72b80bec030200890000030306b001e2008201d4ede1810114adf433d203ab0008280115ec9187017f920bd503030089030304ac01dc0082018880d9d50112efd932ec20000801e40111eca0d68b199ea7e0a70edbfabaef168e81c58b08bbae84b70fedb58ed305ab87e99b0cdd8ef3b703e2f4dbcd0b94fbe5e952cec0b10884d5cacd13d8bdc3e901e489949510c897a8cd17fa9eb2e976d8a0c108a8dfaadd178cedbf950598b98fc110eca188dd189ea892f90ddbfaedc1158e81f7dd0c93e7dff313c5eeea8f0983c1c4d710b5c8cef302e2f58e9f0a94fc98bb18f98aacf30784d5fd9f17b0f79fa505bcc2efd114a0d1848902ac9cd4b512d8bdf6bb6489c6e71190aae8ed2777e90bb403020089030303bf01d40082018f90cb870111e4d531dc0303008901e0001b0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block37 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨97,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 270 0x303030343dbb7a70110f5ab32c50e000e01b90106ffcbaaef01ecc595cf09e4c5e0a104d1bfcb8102b8e3d4c904a6dff895059dde89fb089888a8e3098f86bac903858293c30181d686c10b64990ba53c00075901c301d8008241f2bfcf010eefdb319e0f000859010894f3dbb10bb18abde10493f9eccf07b090ceff06bbd4deb707cfc297ab02badaefd509e7c4a4fd04d2dcfda701c69eff8d428aaaaf0b5e990b8a03020089030302a001d3008213bf86f1010dfddc30a95100131d019ef996df010ca59c2ef30a000a2301062901030301cf01c6008201faf6f3c7010b819b2ded0303008900000000030301050081002200070401070100090401030300000103008108002f0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block38 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],85,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block36 (.cons rankNinePacked7V6component_49Block37 (.nil)))
      22 939 0x1698a8f6dd1691a7a9bd1683a48efd15fca2c1dd15d99abfbd15d298f29d15c495d7dd15bd948abd14dafdd0fd14d3fc83dd14c5f8e99d14bef79bfd149bef99dd1494edccbd1486eab1fd13ffe8e4dd27fff189f727f8efbcd727eaeca29727e3ead4f727c0e2d2d727b9e185b727abddeaf727a4dc9dd726c2c5e49726bbc496f726adc0fcb726a6bfaf972683b7acf725fcb5dfd725eeb2c59725e7b0f7f723c7ef98d723c0edcbb723b2eab0f723abe8e3d72388e0e1b72381df949722f3dbf9d722ecdaacb7228ac3f2f72283c2a5d721f5bf8b9721eebdbdf721cbb5bbd721c4b3eeb721b6b0d3f721afaf86d70da8a5949d0da1a3c6fd0d93a0acbd0d8c9edf9d0ce996dcfd0ce2958fdd0cd491f59d0ccd90a7fd0beaf9eebd0be3f8a19d0bd5f586dd0bcef3b9bd0babebb79d0ba4e9e9fd0b96e6cfbd0b8fe5829d1f8feda7b71f88ebda971efae8bfd71ef3e6f2b71ed0def0971ec9dda2f71ebbda88b71eb4d8bb970aadcec8dd0aa6ccfbbd0a98c9e0fd0a91c893dd1e91d0b8f71e8aceebd70a83c4f99d4f3cf206f703a80392000704c2010d27012eab02d3008201cfa8cad50116d5e33ce40303008915000b1e01077a0130a002b7008203030800060483010662010303070002d5c1878d08a188a8dd08d5dcf29305a6b0cbe304dce7f69b02e0adb89f01e29099a104c7f3ea8903c9d6cb8b0198c7c3d906afba9bf30b69da0cc7030200890000030331d00283008253bcf5cd0116f0a536df580008190103030000030301b8c09ad101159ac635f3110008220104e7a5a1010186d20c8b03030089030369b4e79b0113fea834da1a0008500102cbd0e904d7bcf906c1ebc708cdd7d70bdfb9ef01c7e9d302ef9d9d03f593a5059cc6ef0680ffb506a2bcf70b7be60c8031000602a70104cf01ee00820181d78db90112b0a334a90303008915001501010d01fe012df9c3b1dd02eb93dc9b8107e5c88dedc9029cb9a3b69d06c8939ca4817f84b1ecd505f9b8e3bf9d30a9f987f105d28bc78ceb08fcdcd5bf0583b18ea88707c0cba791ab03e5fc9cdebf06a396b5c7e30397a1e3f9db05d4bbfce2ff0dddc881e702caf7e0eb8b07c5ac92bdd301fc9da886a706a7f7a0f48b5ee8b6bcdf05d99ce88fa7108dfdd7fb05b1efcbdcf507ef89e4c69904e39592f89107a0afabe1b503c5e0a1aec90682faba97ed02f785e8c9e505b4a081b38902cfd8cc97b3058cf2e580d70280fe93b2cf04be98ac9bf301d9d0f7809d0496eb8fe9c101b2a3dacdeb272a8405f603850302008903030601f1000c0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block39 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 1270 0x30303030700528293cecf06d8c1dbb1eb06a5bce188a30cabfca8ebbf058cadf28bcb0b92edb9eee70adfe8bfc59f04a6a3fdb8bb0189c1dcb289079081a495a506dcfca9ebdd23b7e7def905c3edbaef850bcaad82d2a10b97a888a8d904dde3c69bf501f8c0edf8fd07ff80b5dc9907cbfbbbb2d10192b6f9a5ed06b2ecccb5f90cb9ac9499950c86a799efcd05cce2d7e2e902b080b6dcb708b6bffebfd30883bb84968b01c9f6c289a706eaac9599b330e7d38ccf0cbde6e2d3870684a2a0c6a302e7bfffbff108edffc7a38d08bafaccf9c50281b68aece10ba4d7f3d6af04eb93b1c9cb01ceb190c399274afd0b8f01f20006028d01029e01f30082019bbbb0db010b90cf30ba030313000603d101068faba1b4d307ead7f9ecff0ba1b1aaddd70cfcde83968308a5b99497df0a80e5ecd08b17baf4a8e301f2e7cce18f02e0bdf8fda504bbead1b5d107f2c482a6a909cdf0daded504f6cbebe0b106d1f8c498dd0a88d1f589b50be3fecdc1e109a2e7d1a6c90afe94a9def50194e9b1b7cd02f09689eff90bb8f5c489d50d94a29cc28103aaf7a49ad90586a3fcd38505f3faa8ef9b07cfa781a7c70b8680b2989f0ce1ad8ad0cb088a889bd2a709e5b4f48ad30d9c8ea4fbab01d7b6d49bd702c58d80b7ed04a0b9d8f09907d79389e0f109b2bfe2999d0aa0968eb5b30bfbc2e6eddf0ce9999389f52742f40ae503020089030301f801ea00820303039085b0a90ad6c8eeed19e3cfebf521aa93aab9478ae4e38d4ed1a8a1d15ddeaf9ed965a4f2dd9d698894bcbf70ced7fb837fdbdef88b0187a2a2b6cf0d82bfd7a314c98395e723d68a92ef2b9ccdd1b30194f7febceb019cbec1fbaf0bcb94e0b71391d89efb38f2a9d7cf40b8ed96934fc5f4939b578cb7d1df5aefd9b18162b69cefc571c3a3eccd7989e7ab91019eeab8e3e506b0c88aa915bdcf87b11d8492c5f520e7b4a59728adf7e3db37bafee0e33f81c29fa742e4e3fec94aaba7bd8d4e8ec99caf2709f7a52f8703c90006028601060e01030301e501e4008200000a000601f4010cf79df8ceb509bef18ab8a902ce97ae8c910dc5ef988a850adc93c9afc907a3e6db99bd338cfeeda50baae4e8eb9902b6cc85d6930daea3efd48706bdca93a7ef03859da591e31bc1d6b7a70b9399c0b59b04a2bfe489836a92f5f2f70a95b1d08dcf06dd84e1f7c30e9cafdddfab0ae482efc99f07faa7a0eee304c1fab2d8d70c81a5aec0bf08c8f8c0aab30e84e4b5a9ad0accb7c793a103dbddeae78923b0fcd0fd0be9da868ac108b1ad97f4b501c0d3bbc89d0cb8aba5c69103c492c2b18b0be5d49aff07cb90d082e70492e3e1ecdb09cecfd6ebd50696a2e8d5c90bd28eddd4c3273b800aae01ea000e01fb0109cff2d7edf906d69e9a9afd62f59ef5850cf9a5d8de890da9849bfb9d0aafafdea8a104bc86e382a901c2b2a5afad07cdcac2a3ef04d3f684d0f30df0d280e6fb0af6fdc393ff0ba6dc86b19308ad87c8de9702b9decdb89f0ed08f87a1a303c8fa978fdb4fa5d9bcdf09ec81d5d2e706f2ad97ffeb07a28bdb9cff04a8b79dca830dc59399e08b0acbbedc8d8f01c6d281c5d10ddd82bbaed507e9d9c088dd04f08582b5e1059fe3c5d2f502a68f87fff90bc2eb84968108c996c6c3850ed4aee3b7c70bdadaa5e4cb05e7b1aabed302eddcecebd708f8f589e09905ffa0cc8d9d0c8ab8e981df2734850a8d0302008901f100050c01070401000100050401030307000104008108002f0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_49Block40 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block39 (.nil))
      23 1247 0xdecd9c11b9197ad18a1e0bd088debe10fd3bbed1cf7f9d91a88c2e909f4ce8d01ead3df0f8f91cb0c9fdadb19c498c703d1b68b10f5f3f70e86bd871baafaf3079efae314c3b8cf11d481df01c08d830985dd8f16aa9afb13bae48b03a6efaf18d5a7c908c1b2ed05d1fbfd12f6b9e91abc89f50aa8959907b8dea914dd9c950cd3a1e719f7dfd31788a8e306f4b4871ca2eca10c8ef7c50484fd9727018cfe0db3030201a400055501ae02cf00823db0bb950114f6da3ab30f00062b010506af01e6f7c901018afa0da60900062b012bd602c9008201cfeb89d70114d09539fd11000a088f010de6a5e301018bf70cec03030089030329df02b1008246978f890114e2da388020000d04de010704d8014f9eebff0ed3f6a35fb4b0cb1ee9baef16e4a6f33f94c48726f9ebbf4faa88d30eeaafcb379accdf1efff49747b091ab3faafdaf67db9ac34fc0c1fb0ef5cc9f57cba4a11780aec567e0e8ed2795f3911f90df9547c0fca92fa6a3e157d6c0f51796e7ed3fc7858127acacb94fdcc9cd47d7b5d1078cbff557ecfa9d17a284c168a494e527d99f890fbec6c137eee3d52fe9cfd95899eced3fff94a568afb1b927efd8b1509ff5c538859cfd60b5ba9158b0a69517e5b0b968c5eae127faf58507d5ba973085d7ab17eafee3409b9bf7389687fb60c6a58f48abccc707e0d6eb309c90d358ccade740b1d59f68e1f2b360dcdeb72091e8db07f7909330a7ada71081f2b938b28fcd2097b78548c7d49940c2c09d68f2ddb150d884e9108d8f8d58e2e78f1897f1b368f8abdb28adb5ff0887fb9130b898a51092ddb74f73d40c02c0000704f90106ed0298008201d0d2e09f011195c035c511000a01f20104be028a00820303070015b6c3b8ad09d3ce928109a7b7f4a914de96fcfd08a2f59ba113d9d4a3f513adbe869d07cac8dff101d98e8cdb0d8fed95af0ce3d6f7d70180e1d1ab0bdf949ecf1795f3a7a316e9dd89cb0b86e7e39f08d1cc93b71488ab9c8b13dc94feb307f99fd88712d7d2a5ab06f4dcfeff06c8c6e1a711ffa5e9fb0c8deb96e52af5f0b91798b481e10bb5bedbb51693f1a8d90ab0fc82ad0a84e5e4d515bbc4eda90fca8a9a9303e794f3e703bafed68f0ef1dddee30980a38bcd14b78294a10ec5c7c18b2765d50bf601d1000661010490028b0082018fa88cd1010f8bd633fc11000c6101070008818afca90584afb9b902b79faef709ede0eb8705b2d7c6df01d6e593930a9c88f8ad08dddb96f506efe1fd8f05e0ffd48505b1b49bd70b5b880bd43e000602a60103900282008201e6aa8ce9010dc2a632e81100081d010303030302e001f900820190c6c4c3010cd6db31bb15000802890109e48be9f3a908da8dfb91ed06c6929dcef505bc94aeedb90a9f85868d0b90a590c0d108fca9b2fdd907f2abc49c9d01a5aacfddbf1bace0fc830a97b4fdd58b098db78ef3cf03dbc1e58ca302d1c3f6aae73dc898e7ef0bc3cea4a2b308c7f08fe9eb07bdf2a188af05a9f6c3c5b7049ff8d4e3fb0afe87a598cf09f489b6b79307e08dd8f49b06d68fea92df098ef5d4810b8f95818ec508fb99a3cbcd07f19bb4ea9102bfa68b82e501b5a89ca1a90bb1b0b8fab10aa7b2ca98f503dab1d5da9702d0b3e6f8db3cb889b5e30bc2be94f0a704f5bda0b1c903ebbfb1d08d09aec2b7adaf2752e70ba403020089030302cd01f7008201b498e6bd010ca5a5319a030300890285002b0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block41 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 850 0x502b301ab0282008201a7f7f7a50109fee82fcf10000e02900106869c87ba8308b3a3ecc4ef0d8db3b6dac70294b6f0d2f34fd9bef6cf02fce1a481bb07d6f0ee97930a83f8d3a1ff0b9abcc5e7b521bfffdfe104fbcfc9f5b907a8d7af80a505e3f9fda481089181e2aeed0ceb91acc4c501f294e6bcf1089cf997afd90aca80fcbac501fe8c9bbddd04ab9480c8c902e6b6ceeca50593beb3f79109edcdfe8ce90c9ad5e397d50b95aacacb02b89d8fd5b70792acd9eb8f09bfb4bef5fb07fad78d99d70aa7def2a4c301dbea91a7db0488f1f6b2c7059fb5e8f7fd07ccbdce82e90ca6cd9898c101add0d290ed02c494c4d6a304f19ca9e18f0687e09ca6c5273fed0ae4030200890303029801fe00827ed2ccdf0109bd9e2eff02820008220103030200060299010303028101f800826791c0f50108e3f12e80030300890000000007cbe693a6df09938bf6a3fb0ca1d7bc9eb30de8fd9f9bcf07cecf92e69b0995f4f5e3b70ca4c0bbddef0debe69edb8b07d083d2c5f90997a9b5c3950ca5f4fbbdcd0ded9adebae907d2ecd285b5099a92b582d10ca8ddfafd890df083ddfaa507d8bed184ad099fe4b481c90caeaff9fc810df5d5dcf99d07dba7d0c3e909a2cdb3c1850cb198f9bbbd0df8bedcb8d907dcdc90a3c709a481f3a0e30cb2cdb99b9b0df9f39c98b707dfc58fe38309a6eaf2e09f0cb5b6b8dad70dfcdc9bd7f307e0f9cfc2e109a89fb2bffd0cb6eaf8bab50dfe90dbb7d107e2ae8fa2bf09a9d3f29fdb038df1a68ac92738a90ac10302008901050081029100050c010c0283010501ff010784cb87d7b30f80bddfc0df0eef84a3acf706e1d88fafe30ebad7eef1bf06adabdaf4ab069bf29ee0c30e97e4f6c9ef028cbfb6d8850a88b28ec1b109f6f8d2adc901e9ccbeb0b509c2cc9df29101b5a089f4fd01a3e6cde195099fd9a5cac108a5c780bfe9189aecc2d506e1b0aeed0882d48898990fdbd3e7d9f507cea7d3dce107bcee97c8f90fb8e0efb2a503adbbafc0bb0ba9ae87a9e70b97f4cb95ff038ac8b798eb0ae3c896dac702d69c82ddb302c4e2c6c9cb0ac0d59eb2f70ebececaa7cd06b1a2b6aab9069fe8fa96d10e9bdbd1fffd0290b6928e930a8ca8e9f7bf0e8aa295ec95272be209e60302008901f100080401000003030700010400810a00330101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block42 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block41 (.nil))
      23 2042 0x605fb0116a3bcff01cbaabb3daad4bb28d2c1f726a9b4ab11d1a1e74db0cbe738d8b9a346b5a38331dd90bf08acebb758e4a7fb56bb9aaf41e387eb18b2e2e303dad09f2bf6aec1179e9bfd52fdc5fd3ea5b3b93bfca5ed27a493a96383bda94eabaae55c8894c547b082811dffdcf909a7cab506febce957b5f9ad2e85d4a519adc1e1579c91c542c3ff811993d9f904bbc7b50292b9e952c9f6ad2999d1a514c1bee1229ea8c10dc695fd49a5bffd34cdadb932a49fed1dcc8da959abb7a944d3a4e507dfb3ff5896f0c32ee6cbbb1a8eb8f717e5abab038d98e73eecc2e72a94b0a337f19a83239987bf5ef8b1bf4aa09efb47f791af339efeeb09eed9e35aa696a71db2a5c108da92fd44b9bcfd2fe1aab92db89ced18e08aa954bfb4a93fe7a1e502f3b0ff53aaedc329fac8bb15a2b5f73dbe949928e681d55181dff74f0185910d8202c2000702e101b202d500821fb9a7f70113e1cc38e003031100080da4013da7e2b95dc0b88534f6d0ad558fa5f92494ac9544ad81e11be39a893bfbefd55ae8d2bd1286959952b7c0b109d5838d41d59c9961edf1e539a48a8d59bcdfd9358bc18755a496d32cdaaefb4cf384c71bf88ae33c90e0af13c6f8d733dfcea352ccb18b09e9f3e74a9b9eff01b8e1db39b8fae759d1d0b33187e8db51a0bea724d2fea344ebd3ef1ca1ec973cbac1e30bbfc7ff2bd89dcb038eb5f323a78bbf4293eea762acc3f339e2dc9b59fbb1e72980b88349998dcf20cfa5f740e7fbc31cb6dcf13ccfb2bd1485cae5349ea0b103a3a6cd23bbfc9963eda7b11b8aea8d39f7ccf55a90a2c131c6bae951df90b520e496d140fcec9d18b384c538cbda91149abbbf34b3918b0be9a9b32c81feff6482988b1b9fdae75bd185ff12eec8db57b8bcf90ed5ffd54f87aaed06a4edc94aeee1e7028ca4c346d698e14f7d950ce302c1000601920128a702c8008243fdfcc90112ca8f37d910000a34010afd02b400820303070024ffa1e5016e830cb3030300890303098502b6008201a98fb0870110aab936882a000e04c90108baf2eb8f0295b9c0af02d6a68cb106809dfdc101afe0cba95cbdeae5059ac588bb06efc1818301de9782e94a87d6a303b392fbb10b62c60c903a000601e60105a902aa0082019ac9afef010ed0c234ee11000903ea01c0d49b9112dae7bef501e0f4aebd10fb87d2a115f8c1c1950dbbc7f8f91498e1d4c10bdbe88ca513a8f1de970aebf895fb11c991f1c3098c98a9a70e89d2989b05ccd8cfff0ca9f2abc703ecf8e3ab03cb938ca312e5a6b08701ebb39fcf1185c6c3b3168380b2a70dc686ea8b14a3a0c5d30be6a6fdb713b3b0cfa90af6b7878d11d3d0e2d50996d79ab90e949189ad05d797c1910cb4b19cd903f7b7d4bd0bc4c1a6af0387c7de9309e4e1b9db01a7e7f1bf08f4f1c3b137f7fb95088581cd87275cb60be701c6000602840104a8029e00821795d1c5010ddc8b33ba10000802850105c5defc82ef04a5a0dcdfcb01e4a49e998343e5fef5df05bcff9d98eb049cc0fdf5c701dbc4bfaeff3b86a08bdb05b8cfade3e90498918ec0c501d794cff9fd36d6b0d6d905afefcef9e5048fb1afd6c101ceb4f18ff92df6d1ecd5059eb091a5dd03fdf1f282b901bcf5b3bbf11cb79498cd0595d0b2bbd903f5929398b501b495d4d1ed13d7b5aec90591a0c386d703f0e2a3e3b301afe5e59ceb0fa7c5f9c70588c0e49cd303e882c4f9af01a78686b2e706c7e78fc3058490f4e7d103e3d2d5c4ad01a2d696fde50297f7dac104ffe185b2cf03dfa2e68fab08dcebf3e7b92759ce0bdf01e60007028d01fb029b00820198f5f4bb010da6cd3398100008028c0103030303070040d2f6c8d902e7e3bd9add07b684cabee509dd959190e909d8e48fccfd37f0f3c18105869280e58907ada2c7b78d02dce8f9b18f0583f9c0839309d29acda79b31a7b19b9f2cf6afd7b302d486f6a9b707a2a883cdbf09c9b8ca9fc3079594ff81fb09bca5c5d3ff02c2c2f09a8704e9d3b6ec8b04e5a2b5a89f078cb2fbfaa312d0a6c0ab02b9e0ed92af09b1ab81eab110b7e5deb504ded8f382bd0785e9b9d4c10781b8b890d509a8c8fee2d902aee6a9a8e104d5f6effae505bda1f4e702accde8c6eb06faeef5eaf309a1ffbcbcf704d1c5eeb6f906f8d6b588fd02a89ce782ff2751920bc801ee0006028c0103960295008214f9dfed010c85da32b4030312000603ba0104ebba94a2b50692c6c9b5a908e0dfb3db910a87ebe8ee8504aabfbfd9c905d1cbf4ecbd089fe4df92a509c6f194a599048a8295b59305b18ecac88707ffa7b4edef09a6b3ea80e303c987c0eca704f093f5ff9b07beace0a58308e5b995b7f702c79297dacf03ee9eccedc306bcb7b793ab07e3c3eca69f028697c391e303ada3f8a4d705fbbce2cabf07a2c997ddb301e5da98edad038ce6ce80a105daffb8a68907828bedb8fd01a4dfc4a4c102cbebf9b7b5059a84e3dd9d06c19198f0910184a29a808b02abaecf92ff04f9c7b9b8e706a0d3eecbdb63e4efdbd5028af1a4eec908eeecd8f1c32748b40b9d03020089030302cd028b00827fe8feaf7d9c888b78829bc375b5a59f68b4d5eb65e7dfc760cdf2ff5e80fcdb01dcdaeba901da8df58501d4f488bd01d2a7929901c5a6c2e501c2d9ccc101bdbfdff901baf2e9d50196bdf1dd0193f0fbb9018ed78ef1018c8a98cd7f89c9997cbcd2f577a2e6ad74d5f08901f3afded701f0e2e8b301ebc8fbeb01e8fc85c701dbfbb69301d9aebfef01d494d3a701d1c7dd8350a0f8914dd481ed48ba95a545ed9f8101c4c78dcf01c1fa97ab40d3b2b9270adfe430fa0302008903b6002b0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block43 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],97,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block42 (.nil))
      22 323 0x30315da0885008201c9ab809b010bb4a9489a15000c2e010ffe06950400055801061d018203031aea069300826490d48d010dd6d6468913000c2a0106300116ab0fcf008203031eb4058b008236d8b987010f8ec2448e18000c3001128504ac008203030700030335e107e210000524018a03ca00826bb4f1850111ede03f8d0f000a2401030339f606f90082030325c703b200825eaeade90112a5fe3e911a000a2a0110efdfc9010180ed0df80a00067c0125fa039500822db0f1a3011390a33ce110000a520105dcb7f108a9f2d10980ef8f0bcea9ef098fa6a702e3a69b0cb3ddc507a79f9d04919f9709f4d9fd0beb989f0b0180aa0deb03020089030327d5038d00826d98b3d1011386a83ca848000a2a0118c9f3f5010184960dae0303008903031b9502ea008252fb9d8f0113cfab3aa1030300892400290101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block44 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block38 (.cons rankNinePacked7V6component_49Block40 (.nil)))
      24 644 0x3030bf8089d0600080c0110c307880400052b01050299011f8105a1008201869982dd010fbef345b411000c02a50114ef04b1008206000601f401259d0ce9008203032383040b000502910106b3c0b9fd1dd1d5f8914c8e80f4b963ac96b2cd37c2cdd1b14ee0e38fc57d9d8e8bed0194bba3ca81508a949d8b67a8a9db9f0195e4d4d7c70d82b5fddb018199a1b4bf0198b7b6f2d326f3add6fb3e91c3958f43b787cba75ad59d89bb018991c885e32fa9abf774c694e2db018be4aaa0ef1aa0a1859731beb6c3ab018d8ddbaeb504abbcd4c932e7e7d0f14a85fd8f851e9cb4ade935bac9ebfd63f6f4e8a57b958aa6b936e3faf9c34e8290b7d77cbebbb3ff0193dcd0f2934fabc1c59d66c9d783b12298c7d6bb2711a09b43ad0302008901d4000c02f60107000303328708f800820303258703e8008201bdf0ef910112dcbc41bd0303008921000802cb01158003b00082030307004eabc3fd2da3c19145dabddb03018abe0df51c00062a0129e602f3008266bfbac30114c7ab3cd4030312000801e9011af7a7e501018af50dd90303008903032b9e02e3008201a7c18c9901a8dad89d01ab8df0a501aca7bca901b2a7b8bd01b3c184c101b5f49cc901b78de8cd01b7dacecf01b8f49ad301bba7b2db01bcc0fedf01c2c0faf301c3dac6f701c68ddeff01c7a7ab8301d88dd3bb01d9a79fbf01dbdab7c701dcf483cb01e2f3ffdf01e48dcbe301e6c0e3eb01e7daafef01e8a795f101e9c0e1f501ebf3f9fd01ed8dc68101f38dc29501f4a78e9901f6daa6a101f7f3f2a501f8c0d8a701f9daa4ab01fc8dbcb301fda788b701fdf3eeb901ff8dbabd01ffdaa0bf2714cfbb3bdd0302008901e3002101010912010303030306000303060900080101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block45 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 1072 0x303039c02c706000a04c401070006c0c7c9cba7099fc3a39ea301a1e9bdf8db0480e597cbd7049ffebf9f8306fefa98f1ff0cbcf1cc97f701e09c8d9fb3038fd9fa88f105eed5d3dbed0baccd8781e54ff7c889a16f90efdccd03ce8cc9afc9098c83fcd5c10beaffd6a8bd09e9cff3cfc50cc8cbcda2c104caf1e7fcf907a9edc1cff507c986e9a3a10aa882c2f69d02aaa8ddd0d50589a4b7a3d106b8e2a48d8f0997ddfde08b019a8498bac303f8fff28dbf04989999e0eb06f794f3b3e70cb58ca6d9df01d8b6e7e19b0387f4d4cad905e6f0ae9dd50ba4e7e1c3cd4892a2cb8901f7d08fb4c704d6cbe987c3068689d5f1812734b10adc01ee000602a70103a202d0008201c5bce9930107e3a32edf1100071d010602b3019502cd008201addaf0a70107ce962eb4100008028a0105acdd889c890895c28da7cd06a1a5fbd502ef86ab8799039a94d2fded0682f9d889b10bd4c3e2a0b95cbdf5e8fd0290f0b8aedf04f9d5bdbaa30acb9fc7d1ab0db484ccdcef0ddf92f4d3c302e78d889c8708b8d792b38f0ba1bc97bed309ba828a978b0ca2e78fa2cf0493c6a7f6d706fcabad829b07a7b9d4f8ef0a909eda84b30280fdf2d8bb04e9e2f7e3ff069e95baa9e10986fabfb5a577d9d889ad03e0bedd94f1048bcd858bc506f4b28a97890cc5fc94ae9101cdf6a7f6d50382a8eabcb705eb8defc7fb0bbcd7f9df8344d28da7c701f984cfeda904e1e9d4f8ed06969c97becf2731960ace03020089030302fe02cb008201f19de6dd0107a6a32e9f028200082b01030302bc02b700820303070b000703dc0102bd02bb008201858ab7e901069beb2c8e0303008900000000019dbf989b609ab68f01a685de9503068ce32bfc0303008910c68a9b0105e2a82bd8030300895fc7809901848291ad2c80db8f0305b6c02a51000502fc010197ca95c54fccedb90197fbded94ffeb6cd0198def18150e1c8f5019990ba9551939289019b88a7f9538affed019bb9f18d53bcc981019c9d83b5549fdba9019cceccc954d1a4bd019ce7b19354ea8987019d98faa7559bd29b019dfc8ccf55fee4c3019eadd5e356b0add701a0a5c3c758a89bbb01a0d78cdb58d9e4cf01a1ba9f8359bcf6f701a1ebe89759eec08b01a7a1e8af5fa4c0a301a7d3b1c35fd689b701a8b6c3eb60b99bdf01a8e88cff60eae4f301aadffae362e2d2d701ab91c3f763949beb01abf4d69f63f7ae9301aca69fb364a8f7a701acbf83fd64c1dbf101acf0cd9164f3a58501add3dfb965d6b7ad01ae85a8cd668880c101affd96b167ffeea501b0aedfc568b1b7b901b191f1ed6994c9e101b1c3bb8169c692f501b1dc9fcb69def7bf01b28de8df6a90c0d301b2f0fb876af3d2fb01b3a2c49b6ba59c8f01b3bba8e56bbe80d901b3ecf1f96befc9ed01b485d6c36c88aeb701b49ebb8d4f0596bd2ab0030200893afefaed0104ffd929e103030089030305000380000501010301003b0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block46 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block45 (.nil))
      24 662 0x802c4012cb80792008203031dcb03b8008201abfafef9010eb4ff379319000525010704e6012f9f06a90082030316f2039e008201f185e595010ceeb735c719000c01f6010bcb038a008201afa19bd72f86b4d32ed1ba8b01aeb7a6c72db2cab301ad98b6ef01ace3bca72cc8d5a36cbbcbc101eca1b7fd01ebecbdb56bd1d6b101eacdcddd6ab2e6d969fdec9101e9e3d8cd01e6f0fed566d697d166a19d8901e68789c56582adb101e4e899ed01e4b39fa56498b8a101a48baebf23f0c7bb23bbccf301a3a1b9af229cdd9b01a282c9d701a1cdcf8f21b2e88b61a5dea901e18bcae501e0d6d09d60bbe99901a0aedfb72093f8b36086eed1270bfab1348c030201bd00082f0106c802f104000802dc0132b805bf0082030308d20381008201fca493e3010babf433b419000a02ad010802b30106ae02f4008201cb9593e1010ac0fd32a9110009028a01dbeb88b2e304f387a1aa8f07a1bfd398e708b8dbec909302d0b1e5e6af03e7cdfedddb069686b0ccb307ada2c9c3df028ad594c09503a1f1adb7c105d0a9dfa69906e7c5f89dc57f9bf1f3e10296b88aeb8d04c4f0bcd9e505dc8cd5d1910ac4e0afd9b90bdbfcc8d0e502adfdf7c0fd03c59a90b8a909b9a78d8d850ad0c3a684b101a2c4d4f4c902b9e0edebf508f3cabbe6eb0a8ae6d4de975ce883ceaf01f4849cc5db07e891999ab708ffadb291e30bade5e480bb68caf9f9a707a2b4c7f49d08b9d0e0ebc90ae88992daa122eea8d38d06dcd7f6ce8307f3f48fc5af02d1a6dac1e52743b30bbf03020089030305bc02f100820182a7b1bf010a80d6328e03030089028500062001048002d600820303070900051401049702e0008203030303070b00051e010303030303ea02db008201f5f9caf90108c7822ffc0303008919002d0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block47 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block46 (.nil))
      22 225 0x303030316b806c900827ebcd5cd010bbec541fe14000e1e0118fb05bc00826bd6d1d3010ca2e43fdd100012790115fe0e9e008203031adc04f10082479ada9b010d948a3e8b18000c25011af60dfc008203031bbf04c7008201ecd1f3e5010dd9e33cf719000c2a010ac7048b008206000924019b0490008233a6ffeb010df8883b920f000e2401070100051e011cf303ef008247d5b5f3010eacf939e910000c1f0103031dc003ce008201bb9aa6b1010e9aea38a513000a240103032aab07d8008203031dda03c800827c9febcf010e87fe37ff030300891e00290101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_49Block48 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block44 (.cons rankNinePacked7V6component_49Block43 (.cons rankNinePacked7V6component_49Block47 (.nil))))
      18 406 0x3037ba34cd2008208000b03a701f7f78cfe8d0df4a0d6a1038df284f9c904cdf0f78b9d01b9e7f4f0c102f9e6e782954fe2ecebfd028fe1defdd102efe19886bb04afe08a988f0285dc9081f703c5db8293cb31d1fff8ef01f1d0f28ac304f1ced6adeb0187cbea85ff5fb5ae9797029fb4a0a8eb059fb284cc9301b5af98a4a703cba7f4c38b058ba6e6d4df02e1a2ecbec704a1a1ded09b0581a197d98501979eabb19904979c8fd4c12d99a3acd502c391ffcbb9048390f1dd8d01d98cf7c6f503998be9d8c903f98ba2e1b30f88b6b9c7038f869adcef04cf858ceec30582e7bded01c581d9cfc102a58192d8ab2703eb964ac2030200890001ed000a01ae01051f0111b708fd008201aedad7b10109aeb5458411000e1f01139e08860082018a8dc9c5010a8e8343fc0303008915000a370115d106f0008201c999a6d7010b90ae42bb030300891500070101195b01030302000823010fdfc7d19719819dabe710edefc6810301a2c60a8203ed03030089030306000303062200050101060c01030309ca07fd00820303070b00180101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block49 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 632 0x574018203030d960a860082030311c509ec0082030313aa09d800820303178807f60082030318d707a5008203031cd5cbba853ac6bac3d52be5f4e3db49d6e3edab76c08abbe34a86c7b7870185d0b3e5b90194c8ebaaa12cc5bbf7930eecbed2b13bbdf3bbfb0b4bc208e5049f6b001c0499010190ced5a701018ac20a9f04960303008908cc9ef3cc85bb12888ac58ea8bb12ecc1c892b1c508a8c4e3c4f0b50cc2b282e0b2ed13ad9ebb8fa5c902e2eca196fae711c0d6a4fffeaf76a48b87d3cd06fcd9c0b2bd9f0fd48e8ef0d7950b01a3018075630006690106006693d2e50162ae08f203fb0303008901b585c5e101599508d103f50303008945d1f693bd03f6dab0cd01d4a4af98c30192c993b5d33080a9e1ab489a8ca58f01bed2e2e6b1019de594f4f93fc6a0f7bb5c89f992891ed8d386830b52d008b103f1630006480115c3d5f7b701bb8bb9b6af01878fad8a914bdcfab38101d3cbc4c6b10189acc599bd649d85c38346c3ec97bb21b4acc1810b91b9c0ab03db9395b90b3fb907f703e84200064a0134efdaaff501a7e8eb8ac501aa9e8c9fab17b5a3ddfb40fa8097f3018f98f6e29701b6a8b287a96cf3fde6d1019483b98be301dfed8ec1a14acf84eb8b0b2bc606e903d04400084e0101c4fba9e2e10197ee878ec1019497aaee8f678a8899ef01b2c9dcc0e732cfad84eb0181e5ddcc9501fab2d4c7ad2ba1f4c48701cda5b1f38d01a3eeebbf9f0b1fde068f03c2030200890303030302e9f9f2bbe718aaffe3ddf731bbda97f59914beb680cc891bc0e9e699d129e2c6d1d1bd17d4a08387e30995cdf7b39b29c5d1b1b4e11ed6d3e8d5ab1b86ffa5e0990b179c05c003b003020089019b00370101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block50 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,1,false⟩],55,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block49 (.nil))
      46 390 0x188f1fbf301039bd00ed604d70d00051101fcc7a0e50102d6870de304d00303008901af9f84c301029dea0ce204be0303008966d8e1eb0101f2b40c9d04b30303008931000606010502b8018203030bfd09fa008203030de009ee0f00060a0119c606bf0400080c011dc60589040008140121d9048000820303219d03e300820e000501010375f8e4c4ef976abcc8fcb5e72ad29db1b4891f9681e8fad90dfbd8bca4d16b9bdcf8fbfd0199ebdf97a7d301948dd1b38afb01c2ddd3d1b6d10188d1b5ead1cb01bcffc5ed99f90b27aa07d44d000653016df1ccecbcf35781daa9c59301d2acf6bccfcd01bbbd83f9d7ed26bdf1bdc88501b5f4fcadbcd1018af99b8ddadf0ce9fb94c2d701c79ce7a4999501dba8d68183a7498dc7ab818d0b23e107b503020089030310f7f9f5a0d302d9dfc6f6e310eca7c897ad02ce8d99edbd10dce4b6e0a510d582ee84e110d19289d6ff15abaf93a7f715a7beaefa95078d94e4fe8702af86f6ffad0b20b007a704ae0302008901a000550101050401030305000400
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_49Block51 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_49Block50 (.cons rankNinePacked7V6component_49Block48 (.cons rankNinePacked7V6component_49Block28 (.cons rankNinePacked7V6component_49Block13 (.nil)))))
      32 2252 0x30302000811e10111fdb5ffe916a8a183bd18bdd6c5a70373c608d303cb0303008915bbfc88db0ced97d2ab15a9fe8aa1035ee3088f03bf030300891793afc7f112d2ecd8f109d1e6faf10591a48bf1089787878d03d6c4988d149defe0a90fddacf1a903e6e7abe118eed5e2fd0fedd084fd0bad8d95fd0eb2f0919909f2ada29971a7c49915f995fbb506f4dbf0e702b49981e712fbc4ca830ebb81db8311c0e4d69f0d80a1e79f03ff9c899f19878ac0bb0d90c4faf308d0828bf31997add48f14d6eae58f17dccde0ab139c8af1ab0a9b8593ab05dac2a4ab19c8978f8b1587d4a08b0c86cec28b07c68bd38b0acbeecea7068babdfa716d2d7a7c3129294b8c3069bcef2fb01db8c83fb12a2b7cc970de1f4dd9710e7d7d8b30ca794e9b303a68f8bb318adfdc2cf09a9c3b88104e980c98115b0ac919d10efe9a29d13f5cc9db90fb589aeb906b483d0b901f3c0e1b90fc5acc28d0b84e9d38d0283e3f58d178bd2aca9498481a915d0f2b8c50ccfecdac5088fa9ebc512d3a187930e92de98930591d8ba935195cb9303d6f8c6af18dee6fdcb0fdde19fcb0b9d9eb0cb15e195cc9911a0d2dd99089fccff9903df8a90990ea381abe709e2bebce714a6b5d8b54f4d9807d203b803c300064c0101b1b5e0c4eb57b784abdb08d893d5dd0294cee9d3d5018dd0dfadfd1d92ac8ec902cae8c4d5f7029de996c9af01e5c9fcf9d501c3eabab09f01b8caceed8d0b36e706d203a146000603e30107f7bb9ae9a501d4ad8ec0d109f0f8fcf68903cdeaf0cdb50de3f4c18fd107c0e6b4e6fd0fddb2a39cb509baa496f3e104d9ff86d5c91399d981b3d506d3bce8e2ad30aedcb9d90ac6b8acfbf504a3aaa0d3a10cbff68f88d9069ce882e0850dbcd5808f8b0799c6f3e6b70fb692e29bef099384d5f39b13a98ea6b5b70d86809a8ce33fe481bbbb0effbdfc99c70a9f98ebfbaf03fc8adfd2db0c98d6ce889305f5c8c1dfbf108bd292a1db09e8c485f98712858ff4aebf0be281e885eb03e4a0c3d3f712a3fabeb28305dddea5e0db149db8a0bee709d0d9e9faa303adcbddd1cf0bca97cc878705a789bfdeb346e4afc09b0f86beaa9ea702c0a291ccff10fffc8cab8b06b39dd5e6c7108fc9bdf308acdbb7f3ab0289cdabcad709a9baa8f9dd0386ac9cd1890ba2f88b86c104ffe9fedded0f95f3cfa08908f2e5c2f7b5118fb1b1aced0aeca3a58499068bfe94e68114cbd88fc48d0885bbf6f2e501e2adeaca910bf8b7bb8cad05d5a9aee3d90df1f59d999107cee790f0bd0eeed48e9fc308cbc681f6ef10e891f0aca70ac583e483d314db8db4c5ef0eb7ffa89d9b01f1e38fcbf310b1bd8aa9ff02eec280d2a511ae9bfbb0b104e7ffe2df8913a7d9ddbd9505e4ded3e5bb14a4b8cec3c706e1bdc4ebed4f2e8506a1039903dd000603e301148af2dc9c9708948bcbf6a306a2d7da96c310a88af8dcd74ebc84f7a30ad3efa3bdb708e2bbb1ddd712e7eed0a3eb05ce83b485cb0fd3b6d2cbdf0de282e0ebff01eb9bd0c68b088de78bccdf12939aaa92f310a1e6b8b39304aaffa88d9f09add8f7b0a913b38c95f6bd11c1d8a496dd05caf193f0e90bedbccef7bd15f2efedbdd11481bbfbddf1088ad4ebb7fd10ed83fe85e504f69ceddff10384e8fc80910d8a9c9ac6a513ace7d5ccf907b680c5a78505c4ccd3c7a50fc9fff28db909efbfdcc4d513f4f2fb8ae91283bf89ab89068cd7f985950cafa3b48be938bca3e5f514c3a2e0f29d08ccbbd0cca911aeeae39a9105b883d2f49d03c6cfe194bd0dcc82ffdad113eecebae1a507f7e7aabbb10686b3b8dbd1108be6d7a1e5158ec0a6c4ef0997d9969efb07a6a5a4bf9b11abd8c385af01d289cf9ffb0bd7bcede68f09e688fc86af13ebbc9accc306d1d0feaea310d7849cf4b70ee5d0ab94d702eee99aeee30991b4d5f5b71396e7f4bbcb11a5b482dbeb05aeccf2b5f70ab1a6c1d98114b6d9e09f9512c5a5eebfb506cebede99c10cf18a99a0957aa388faa1158589c686c9098ea2b5e0d50e90fc8583df029a94f4ddeb28e182fe8b0aae94a1c49f0fb0edf0e7a903ba86e0c1b508bce0afe4bf4f23ad05f6039103020089030306bae4bd9cdd05a7c0f290c90380f9dbf8a101edd690ec8d15d5d5bfcba914c2b1f4bf95129beadea6ed1188c7939ad97ad4f7f0c119afe2d380ad17899bbce88515f5f7f1dbf11095c5fa9f8d0f82a2af92f90cdbdb98fad10bc8b7cdeebd17e2febbb6b316cfdaf0aa9f14a993da91f71395f08f85e30db5be97c8ff0ca29accbceb09fbd3b6a4c308e8afeb98af12a2eef68a97118fcbaafe830ee98494e5db0dd5e0c9d9c707f5aed29ce306e28b8790cf04bbc3f0f8a703a8a0a5ec9307a2cfebb1df068faca0a5cb03e8e58a8da302d5c1bf818f16bdc0ede0ab15aa9da2d4971383d68cbbef11f0b2c1afdb01e2c0a685c34f9cdaf9af17f186eafd8716dde39ff0f310fdb1a8b48f0fea8ddda7fb0dc3c6c78fd30cb0a2fc83bf18cae9e9cbb517b7c69ebfa11590ff88a6f913fddbbd9ae50e9da9c5de810d8a85fad1ed0ae3bee4b9c509d09b99adb1138adaa49f9911f7b6d993850fd0efc2fadd0ebdcbf7eec908dd9a80b1e507c9f6b5a5d105a3af9f8da904908bd4819510aad2c1c98b0f97aef6bcf70cf0e7e0a4cf0bddc49598bb05fd929ddbd704e9eed2cfc302c3a7bcb79b01b083f1ab870dcacadef2fd0cb7a793e6e90a90dffdcec108fdbcb2c2ad159883a08aa31484dfd4fe8f06d6f59caa854f18a2058c02fe030200892cb3f8fbcd03f9998dd6d102adf2bdfb8905fad7d2d68d06b0efc7fa810198e3e3c3b508b2ae8cf9bd039aa2a8c2f14e9cb6a7cb049b81cb82cf02cfdafba787069cc090828b06d2d885a5ff01bacca0efb308d496caa5bb03bc8ae5eeef0191edb0ffc704ded2c5dacb0393abf5ff8306e0918ada870796a8fffdfb01fe9d9bc7af32f6cbebe703ffdbe0c6eb01b3d5eeabc50580bb8386c903b594b3ab810781f9c8868507b891bda9f902a085d8f3ad54df8997e504a1c49df2e901d5beabd7c305a2a3c0b2c703d6fcf0d6ff07a3e285b28304d7dc9396dd08a4c1a7f1e105d8bbb5d6bb27169504f402fa0302008909b7002901010504010303050300100101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
end

theorem rankNinePacked7V6component_49_closed : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankNinePacked7V6component_49Block51

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
  change rawFangClosedBelow [(3,6,true),(7,1,true),(17,2,true),(19,1,false)] 53 5 (10^21)
  exact box_closedBelow_iff_raw.mp rankNinePacked7V6component_49_closed
