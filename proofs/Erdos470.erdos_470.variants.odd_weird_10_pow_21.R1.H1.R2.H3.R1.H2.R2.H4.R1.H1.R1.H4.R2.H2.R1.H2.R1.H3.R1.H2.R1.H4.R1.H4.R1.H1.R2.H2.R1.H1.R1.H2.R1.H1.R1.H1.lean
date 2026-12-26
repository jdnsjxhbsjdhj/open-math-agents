import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1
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

/-! Shared rank-seven certificate helpers. -/

namespace FangRankSevenShared642359D6EA855807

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

def checkTwoTailBandBlock (B : ℕ) : ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockWithPruning fangOddSplit true B (twoTailPruning B)

theorem checkTwoTailBandBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkTwoTailBandBlock B fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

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

end FangRankSevenShared642359D6EA855807

namespace FangRankSevenLeaf873BBFA1DA3E57E2

open FangRankSevenShared642359D6EA855807.OddWeirdSubproblems

namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block0 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,1,false⟩,⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      11 28 0xf10013d140104020402040206000901010004020300030203000900
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block1 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,4,false⟩,⟨31,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 23 0x1b1c014120010802010402020011010100040203000500
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block2 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,4,false⟩,⟨29,2,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 20 0x542a010c02010402020017010100040203000500
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block3 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨29,4,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 20 0x542a010c02010402020017010100040203000500
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block4 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,2,false⟩,⟨29,4,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block3 (.nil))
      16 31 0xa1a013626010c020104020200170101000402030400050401040204000400
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block5 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨17,1,false⟩],31,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block0 (.cons rankSevenRaisedFivePackedV2component_10Block1 (.nil)))
      13 64 0x40204020400053601020100100101060c01030100062801070e010b1201121a010b0e0106080100010005080104020300040204000302030b000a0101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block6 : (⟨[⟨3,2,true⟩,⟨5,4,false⟩,⟨17,2,true⟩,⟨41,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 90 0x80c0106100101d301b8008206000c420101d401b8008203020800100801085a010738011666010506010401000c0601091c01053201113001100c0106080100800302060003020609000e010105080103020200030204000800
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block7 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 84 0x3020302040001b76804012e507d1645110c070c1400083201df02010004000c0601092d01184f0101dd020005080101dc04020000030208001c0c01060801008003020600030206090016010100030204000500
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block8 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨41,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block7 (.nil))
      21 116 0x81401061a0101a3019f0082030201eb01bc00820e00097801051d0101ed01bd008201ed027301d718312109040128090a0502000003021b0014080103020080030206006e72784101b41f0518300b19010c16000524010700000001c502010800190101080c0105080103020400030202000800
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block9 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨41,1,false⟩,⟨149,1,false⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 123 0x30201ae01a106000508018201be008203020200018101ea0117314e0901126c22150c1800074f0101f1022f01900b1526081b220102220101010e0501ef0203000003020700000001e302010000030228001408010302008003020600010600810c00150101090c01030205000302040003020200020205001000
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block10 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨41,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block9 (.cons rankSevenRaisedFivePackedV2component_10Block8 (.cons rankSevenRaisedFivePackedV2component_10Block6 (.nil))))
      18 65 0x60c0101c401b40400083001030100093b01030204030011200102010005140101b701b200820302020900050c0103020500030204000302020b00120101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block11 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨41,1,false⟩,⟨137,1,false⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 135 0x30201e001af0600050801f201ca008203020208000e3e010522010106008100000299023001ff200e410e0a28180804010c050295020300000302072100054d01028502000624011308010a0e01d702010000030200800302060001c902296c041d2401830d24252320050c0501c7020323002501010d0c010302050003020400030202000c00
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block12 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨41,1,false⟩,⟨131,1,false⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 155 0x30201f901b70082030203ba01d1008210000701d701080e011146010701000552010000000002b50201c003019911300a450c0c010a0502b302030000029f024e1d2c214002501c6b020a05029b2c00063b011308010a250106008101e702440c2205482306203b2f25180c010e0501e502031a000a0e0101d702010000030200800302060d002c01010d0c010302050003020400030202000c00
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block13 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨127,1,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 166 0x1946e1d1733210c6c0a01010c000b01ae01050d01c70401000002af070005080102ae04020000030208001f0c010d41011901a6310f131370411410080d0c00000043156948150f0d253a180c24180606011022000e3e01f10100103e012e0c0185380d6c3018122113030c000000353501e43d0128211d06091b010c1f000b2801030201df0401000003020080030206001000060601030206000302060700240101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block14 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨127,2,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 143 0x196801860230035b01c2510c10030a000000001000062201cf023301f00922540e0f1e01023c0b01010e0502cb1500062001070100056e0102b5022b370c1101950b1305200202010c0502b30203001700120601081801f5025e0d3019090d443064010c000b1c010106008101e302222a2002170a6c2c3c050a050200150007060103020302060500320101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block15 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 185 0x30204d101d600820800127d010d770183029b3e02240c0f01a20f0604030c0f000a2c01ed0229213901e82223140b29010a0502e70203000001eb09281101836b667324010a22000901880102cd0201a119422241161a01080502cb0203000003021600130801081e010534010285021a046048574f02162f1a0a050210000a2a0142173c5f064241341b360c06180d0e0000000302070001060081000001ef02010000030200800302060003020302062f00340101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block16 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨41,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block14 (.cons rankSevenRaisedFivePackedV2component_10Block13 (.cons rankSevenRaisedFivePackedV2component_10Block15 (.nil))))
      21 112 0x30204c001d500820800065f01029501bd0082030200800a000e6b01085d0107770102cf020100050009580102a801d5008206000901011b5601074c01051e01040100050c010c16010a0a01030206000400060801008003020600030206090010010109080103020400030202000800
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block17 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨113,2,true⟩],141,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 174 0xc7e01080101050801f1040103000617010601ba0103bb0200060801ba0402000003020700130801052101053901c3022436553d2e012358264e080301010e0502bd020316000a12010106008102a3020108001051010283021401f168041d2b160e24010a0502810203000001f30209220f1601236d032124051b02030e0501f1023c011c4224080185262524083f01010e0501ef02050000030200800302060003020302065000360101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block18 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨41,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block16 (.cons rankSevenRaisedFivePackedV2component_10Block12 (.cons rankSevenRaisedFivePackedV2component_10Block11 (.cons rankSevenRaisedFivePackedV2component_10Block10 (.nil)))))
      31 62 0x30201cb01ad0600050801b001c8008203020200090010020103020106008106001f0101090c010302050003020400030202000202050f00100101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block19 : (⟨[⟨3,2,true⟩,⟨5,4,false⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨109,2,true⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      42 43 0x302038401dc008203023ac601fa00821000080184012c0201030202004d01010003020400030202000900
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block20 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨107,2,true⟩],157,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 194 0x3024301a5011e1b1801a7376b36581202010e1300050701030202000801d80104b9020005080104b804020005000b019a01130192010541010381020005080103800200081501051b01d50100061b01d404020300104e0102a9020000030202a80402000001060081029302164d432224223c020c240140030301011005028f02533b0d241106170d481113071d3c0a010101120504003f000b0e010c0801030200800302060001fd023f2a193f0916562424490a0501fb02031b00390101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block21 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨41,1,false⟩,⟨107,1,false⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block20 (.nil))
      23 135 0x20201947d008207000718018601e10082030227a101ff00820d00076f01051401090801096f010569010761012b066201920601822d3d2e5a0c0402010e1100062f0109130105970200000302059604020b001301010f2601020203020400060401060002020080030206000302060d00060101070c0102010005080103020400030205000800
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block22 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨103,1,true⟩],181,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 120 0x30207000e2b0c0b07551105243810250c1100050101054801af010005080103ae040204000d1601062d01f701001a2d0102c30200064b01c2040200000500054101a904010004000f1601130c01051f010604010600030207000000028f0a00050801028e04020000030200800302060d002a0101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block23 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨103,2,false⟩],169,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 166 0xb350105420100000200050801bf040103000a19010700000003850600060801840100102a0102cd0200061101cc0100061101000002b3040005080102b20402000500120601075c0134596c362b05390811566b020c0000007736332c018d152e1739240190130c000000230347366824162e02900c04010c30000b2b01029502403b4a050817030a17242d3f233d0b021005028f0203000003020302062000320101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block24 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨103,1,true⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block22 (.nil))
      21 111 0x10018601110a010b5a0106c70200060f01c604020000000006a9090005340106a804020000106d3201ce060618066c010a000000001600050401030207000106008108000a440105a1020005080105a004020000030208001c0c010608010080030206000302060900240101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block25 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨103,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 127 0x302008004001074010b3201061201ef01000c12010000030203a7040700133201070100056c0102e5023a097d29082a018e0745040a0502e10203000002c702011a000c3701030206030011290102a7023a382f232d07294e1218280403020e0502a502030018000908010302008003020600010600810c00390101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block26 : (⟨[⟨3,2,true⟩,⟨5,6,false⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block25 (.nil))
      21 140 0x3020cfb028900820800077b019201e90300167d0108c30217277302a0361c260206030a0502000006d70216000572010c08010a420104810289008206000701012063010512012fbf028c0082030200800a000906010725010302020006370108b3040100000302000006cf0c0005080106ce0402000003020302060b001801010003020400030202000900
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block27 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 161 0x202019f0180008202020302040001a5020b0f3e4a103d0c230c06365814010e0501a323000c2a010a6801019902270d06500192030f32042e3e010c050197020300001800083a01463b1d4a13350d1c4324050e0c00000f001a5c01111e0106120106040106000202008002020080030206000302060010164f6c2d0b187512020a000000002100050401030207000000018302010a0011010100030204000500
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block28 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨41,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block21 (.cons rankSevenRaisedFivePackedV2component_10Block18 (.cons rankSevenRaisedFivePackedV2component_10Block17 (.cons rankSevenRaisedFivePackedV2component_10Block19 (.nil)))))
      21 111 0x202018a7c0082020800053401000100096901020100075d0102010005550102e901d50082030210f801f000820e0007450105230100000a9704000508010a9604020005000b080100800302060003020302060b0010010108100107040102000302050003020409000a0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block29 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨101,2,true⟩],167,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 140 0xc08010f75010003eb0300062901ea01000c29012b366618733832062d63486d0c00000f00066c01a5010005080103a40402040010250102e3020300050a01e204020300074201c501000e420103020603001134014e0105270b254008357131365a0b0701101100050801070100051c01030202a50401000700090801030200800302060700380101000100
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block30 : (⟨[⟨3,2,true⟩,⟨5,4,false⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨101,2,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block29 (.nil))
      15 77 0x302039c01ee0082030250d3029300821000085a01030202000a0e01070801800302060400090e01089d0200060e0106260106c10401000003020302060b001801010003020400030202000900
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block31 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨41,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block28 (.cons rankSevenRaisedFivePackedV2component_10Block27 (.cons rankSevenRaisedFivePackedV2component_10Block26 (.cons rankSevenRaisedFivePackedV2component_10Block24 (.cons rankSevenRaisedFivePackedV2component_10Block23 (.nil))))))
      23 75 0x30203020405000c06010c2b0105110106eb020005080106ea040200000302080006340105cd04010005000706010302030206050020010100030204040007040102000302040000000800
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block32 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨97,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 164 0x1cd02010000060008560116182921066c040c141101010c0d000a7e01c1021d060c2406243e3a2a0d0a0501bf0203000001b70221170a21036e1a15063636012f070e0501b52900072701072301020206000202060001a9023a2f255d2124082e6a030a0501a702031b000a2f01018f0201000016482e6a03571d091209061932126c240111000000020207000000018b02010026000504010302060300160101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block33 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨97,1,true⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 81 0x9160117310101060081038f0600054501038e040200000600053b01e904010004000f1601100c010e2101060002c3040005080102c204020005001b080100800302060003020302060b00320101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block34 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨97,2,false⟩],183,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 115 0x195b0106008103000512019f040100000500052501f7040103001a250102cf020005080102ce040200050019060103020302060001b835530e547f018f01211430070c000000630f1f590a03cb5f0606010a2400091d01029b025006019d13050d4308600d0a050299020314003b0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block35 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨97,1,true⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block33 (.nil))
      20 92 0x1535010511010c9502000508010c94040200000302080006500108df02000650011f0c010d2e012c490701a432018e5d04080b00050c0107000106008100000000030204c10401000003020080030206000302061d00220101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block36 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨97,1,true⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 148 0x1db018a01946c030b22180a0e0a030c1000090101051501c50401030005019a010501a101039702000508010396040204000c3e01133801086701e70234411701831d070c186008101701010e0502e1020300180018080109140103020302060002ad020100000302008003020600262627071c01bd1d4224600c6606010e00000003020700000002a502013100350101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block37 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block36 (.nil))
      25 129 0x3020302378b02a400820a0007300105110117a7020005080117a604020400055e01000da903000508010da804020000030208001008010c45011001c64a2b0e0b5d0f48180606243c06030301120000160005040103020703000b500105bd04010005000b0e0106080100800302060003020302060b002c010100030204000500
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block38 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block35 (.cons rankSevenRaisedFivePackedV2component_10Block34 (.nil)))
      23 91 0x3020302040500073801592f019a452e190405392002200c050e10000b6a010ec5040100000302000009f50c0005080109f404020005001706010600030203050007110104e7020300052a01e60402030023010100030204000500
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block39 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block32 (.nil))
      17 98 0x20201c4018500820202030204000202020200801400053801065e01050401030207000000000700063801bd0401000400101e01072801060401060100051a010e16010202018d04010000020200800302060003020613001a010100030204000500
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block40 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨41,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block31 (.cons rankSevenRaisedFivePackedV2component_10Block30 (.nil)))
      17 111 0x20202020302040001f10b0a351717064124080a010c000000020207001111365536050c0204321d540c2a0009350101b302010005000916010612010604010600020200800302060003020600018702011200110101050c0103020203000508010302040002020500000000000c00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block41 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨89,2,true⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 163 0x14241f7b0803152f230f190803010201101100090c0103020703000601010718010291040104000646010c01950102020700010600810000000001eb020436141039270804051f3a0707010e0501e9020220041409691f2c100a02010c0501e502050035001445010f2f0101a502112e24491f0c1c08040238030c0501a302030016000a0c010512010080020006040106000302020206000202060b00220101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block42 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨89,2,true⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 111 0x30204c306000e4001143a01018210173c3a01ee4a401e1206010c0f00080101063001e504010004001808010d2d010600000003020381040100000c00091f01f70100061f01f6040200000500080a010302030200800302060002cd020000030202cc040215003f0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block43 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨41,1,false⟩,⟨89,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block41 (.cons rankSevenRaisedFivePackedV2component_10Block42 (.nil)))
      28 118 0x2020291018f00820800071801ab028e008203023be502d200820d0007018a010548011308010812010516010ba502000e1601061e0107c704010000030200800a000606010302060003020600082c0105a7040104002501010b0e010302040300050c01030202030005080103020400020205000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block44 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨83,2,true⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 109 0xd019501074301000002a5040005080102a40402000500145c010f460117257a28300e0826204d0a0000000302070001be0b71205d12386a52091d000b3e0101bf02010005000a0c01071601060401060003020202060008000608010080020206000202060900220101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block45 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨83,2,true⟩],269,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 118 0xa49010801a501052d01b301000c5e0101da01af125801955b01b111011412011000083401049d0200050801049c02000e4c0108270102e4601b1e421e1c016c240c070c0e00070101051b01c904010300111b019f0100050801039e04020005000b0e010f0801800302060003020700390101000100
      (by decide) ⟨134, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block46 : (⟨[⟨3,2,true⟩,⟨5,4,false⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨83,2,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block45 (.nil))
      30 141 0x30203ab02a20082030254a10389008210000801df010302020008150124eb020005080124ea02001228010bff0200050d010bfe0402000008d1080005080108d0040204000c48010302060300133a0108250901ba1639472236305c1006019c04031013000f540106a70401000500110801030200800302060700340101000302050003020400030202000d00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block47 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨41,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block43 (.cons rankSevenRaisedFivePackedV2component_10Block40 (.cons rankSevenRaisedFivePackedV2component_10Block39 (.cons rankSevenRaisedFivePackedV2component_10Block38 (.cons rankSevenRaisedFivePackedV2component_10Block37 (.nil))))))
      27 93 0x3020cd402a000820800066f0103a101f800820600082101189902000003021898040200000dcd0201000003021500160801008003020600030205c202a000820e0015010109200103020403000f040102000302040500080101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block48 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨79,2,true⟩],235,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      46 18 0x3302010203c703a300820700590101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block49 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨79,2,true⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block48 (.nil))
      29 56 0x302039d02b10082030250dc03c0008210000726010d2c011a600102020302040006001c0201030202003301010003020400030202000900
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block50 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨73,1,true⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 124 0x202008004000f0197010504010202070300055501028b02000608018a0100066001096c01091a01055e010508010a46010604010080020008360101c90200061b01c80402030005010105040103020700000001bf080005080101be0402000500070e01060401060002020080030206000302060d00240101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block51 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨73,2,false⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 209 0x10007018d010a2801893e0c2a160e123432070c0e000d01ce010202029704010000028b020520752b4d2012731b150a05028702031b0007019d01051001070193010c7b01d502453202020d261e1b01220d061f7d060110050200001700095b01cf020100003d0d0a01ba0b3205062b780a00000003020717000538010700020207050005460101c502170f060f310f2c090f0c242004010e0501c1022a0d39290a1e171423180c010c0501bf020500000302020206000202060001b902010039000504010302060300200101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block52 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨73,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block50 (.cons rankSevenRaisedFivePackedV2component_10Block51 (.nil)))
      15 228 0x7b1020300051901b0010005610180062a6711390330180c12010c0d00050a01070100050101050d01db0401000006a5020800052001a401000601a201070a01e50401030006730105a704010000060009710105008104d90500061301d80402000400056001000004b90400065e01b80100050d01ed020200051c01ec040203000a1c01096c01051e01038b040100000600054c01115a010202020200800600083e0101060081049d0600060f019c0402000000000483090005080104820402000500051001060c010600030300050a0100800302020206000202060b00120101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block53 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨73,1,true⟩],411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 128 0xa4c010700000000050005018301059102000c50010601a9533c06491b08130530180c010e10000701800104f70200063d01f604020004000e5f010d1601051901c901000c33010106008104c1020700051a01c004020300061a010e20010302049f0401000700050e0106060103020600030200800302060b003a0101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block54 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨73,1,true⟩],333,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block53 (.nil))
      27 124 0x8b3020005080108b204020400060193011a54014122533c012339290b01470b000510014c19084b24034524600804010c0d00090c010701000b3d0106d504010005000906010b08010929010401a93e05012b410d4f040c010c0e000b2001030205d504010000030200800302060003020302061500320101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block55 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨73,2,false⟩],397,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      41 101 0x302000006c7060005080106c604020400062301060100051d0105ed0200060c01ec04020300091c01c90100081c01070c0191040100000500060e0105850200070e01061701db040100000500080201030204ad020000030204ac04020d004f0101000100
      (by decide) ⟨198, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block56 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨73,2,false⟩],295,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block55 (.nil))
      30 122 0x302020008650101e92368303205490c042b05342a030e10000b018d010f8702000508010f8602000a3501581f5c300417085a1701910a0c000963010ba50200050d010ba4040200000abd08000508010abc0200092901152301000007f5040005080107f40402000500130601030203020605003a0101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block57 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨73,1,true⟩],257,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block54 (.nil))
      27 122 0x1000f0c010601000b33010c2d011af3040344570711181b2d2a03031404010e05010003020db919000d2001055401030215a7040ad702010003020ad3040310000c23010a190100000b8d04000508010b8c040300051501008003020600030207090005100108f5020000030208f404020b002d0101000100
      (by decide) ⟨128, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block58 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨73,1,true⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 114 0x302068d0401000900175e0105cb0200061901ca01000f19010005bd020400051a01bc0402000400102801053d01058b04010005000b0e01140801030200800302060004d50a00061b01d4040200000500051101bf040100000106008104b9020000030204b804021400430101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block59 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨73,1,true⟩],339,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block58 (.nil))
      30 109 0x126d010e2401087401098302000674010e41010c39013201891d0901ca470223010c0a0d00093a0107a7020005080107a60402040006350106060103020603000927015232331f27183c3601d81e6b080c0e00091801030206b704010000030200800302060f00380101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block60 : (⟨[⟨3,2,true⟩,⟨5,6,false⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block59 (.nil))
      23 127 0x30208f504af0082030202e502ca0082030201deff04af008219000b019001052901349704cb008206000817010183a903000509010183a8040205000c1c0107120105270113d7040104000519018003020604000511010ddb02000508010dda0402000003020800062c010cc3040104002501010003020400030202000900
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block61 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨41,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block52 (.cons rankSevenRaisedFivePackedV2component_10Block60 (.cons rankSevenRaisedFivePackedV2component_10Block57 (.cons rankSevenRaisedFivePackedV2component_10Block56 (.nil)))))
      17 128 0x3020302040500071d014a9302000003024a9204258f0c00051a01258904040400071a01052e012b810415c1020100030215c004030000030203020615001001010f3901020203f201ac0082020203020400020200800302000019af180005080119ae0402000500050401020206030006010105080103020200030204000800
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block62 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨71,2,true⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 100 0x74701053f0102bb020005080102ba0402000500186001083e0112560105040103020700000001e30800060d01e20402000001d7020000020201d60402000003021400050401130c01030206000305000508010080020206000202060900280101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block63 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨41,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block62 (.nil))
      19 126 0x2010006290182030243a805970082090006018a01030202000202030204000bd90c000525010bd802000a25010a8d0200082501082f0106910200000202069004020b00062f01020205db0401000700091601061201060401060002020080030206000302060d00160101070c0102010005080103020400030205000800
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block64 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨67,2,true⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 25 0x2020302040006002402010302020041010100030204000500
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block65 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨41,1,false⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block63 (.cons rankSevenRaisedFivePackedV2component_10Block61 (.cons rankSevenRaisedFivePackedV2component_10Block47 (.cons rankSevenRaisedFivePackedV2component_10Block46 (.cons rankSevenRaisedFivePackedV2component_10Block44 (.cons rankSevenRaisedFivePackedV2component_10Block49 (.cons rankSevenRaisedFivePackedV2component_10Block64 (.nil))))))))
      24 167 0x8660118a401c4008206000740010b4c0103023782079e0600064c010a0201030231a906aa008208000f010109018a010f1e010656018202020fdd019f00820302020c00050801060a01050002020302040002020489019800820202008002020600020206001d23020c21740c3c0525301101010e2b00052401070100070c01070100090f01020202e104010600090101090c0103020200030205000302040b00100101000100
      (by decide) ⟨33, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block66 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨61,1,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 140 0x300050401020207030006560181010005080103800200087801070180010710010b0c010c41010535010858010183096b4302181811011a09020c0000000012000504010302070300050101051901a3040103000e190102890200050801028804020000020200800a000604010600030202020600020206000000020201ed04011400270101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block67 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨61,2,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 165 0x5018201072a01000002f504000d0e01db01000d2e01c5020100000500055401051c01070100050101051b01bb0401000002a3020109000a2a01029d0200000202029c04020000029702144c48781f3e330203320a05029502032000054001053c01030202020600020206000a00050e01fd0100050e010600810000020201ed0401000001eb020b63346c2b0b03190824241d19010e0502000003020626002a0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block68 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨61,2,false⟩],113,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block67 (.nil))
      19 170 0x30209ff020500051401fe04020300060188010a740109a10200062301000007d1020500054f01d004020300091201053d0105df04010005000704010600030204000815010481020005080104800402000500050401020206006f2d0648131a76341b0b0a0000110005040102020700010600810800060101052901df040100000302070057252e43131d0c012c083c380c16000b160103ad020000020203ac04020b001b0101000100
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block69 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨61,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 101 0x1677010dab020300050a01aa04020300064a010d9b040100050017600101e7030c1e08131e063623070606010e0000000f01ae210d5f1e0a061a2424010c21000b440103020cff0401000700190e010e080100800302060003020302060b003e0101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block70 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨61,1,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block69 (.nil))
      34 133 0xf9502000508010f9404020005000f2001052b01c70100197c010a1501a10100061501a0040203000a3f010e9702000508010e9604020005000744011b760165040348051306060a560606011011000508010700000300061201fb04010004000b200103020de90401000700050e0106060103020600030200800302060b00400101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block71 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨61,1,true⟩],1233,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block70 (.nil))
      34 91 0x302128f04010009001c1601136301030206000106008110d70a00061501d601000c150110c70200062701c60100142701050d019904010000108b0700050801108a0402000500110801030200800302060700400101000100
      (by decide) ⟨616, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block72 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨61,1,true⟩],1125,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block71 (.nil))
      30 156 0x30202000e6601066c0114ff020300053701fe040ad10400063701bf040403000a37012001941632032131020905071e06192d02180d1214000b01830114a1040a9105000532010a90040304001942010b1a0113990409cd020100030209cc0403000003021200093701e90401000400110801030200800302060001934553221203034b5a0c06010c1600090f01030212a504010600350101000100
      (by decide) ⟨562, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block73 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨61,1,true⟩],1033,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block72 (.nil))
      28 184 0x19608400d560b09010e252d1806070e10000501010847011ce1040eb705000525010eb004030005000f4d011b8f02000553011b8e040dcd0500062201c701000e53010601930103021a91040d9d07000531010d880403000500090601123501188902000535011888040c8705000535010c840404000500140801800302060003020000000016d90d00061701d8040bad0400061701ac0404000016b1020000030216b0040b9902010003020b9804041a00350101000100
      (by decide) ⟨516, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block74 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨61,1,true⟩],955,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block73 (.nil))
      26 180 0x302020006670125ff0413850500053d0112ff04030005000d08010e6b010c01870121f1020300053801f00411830400063801f80100060189015209035b4808283c180605011d073c0d1000064c01094e01073e0121810410c1050005510110c004030000030208000b0801094301247a18083e6c071105013519180606011011000509010302030204000a28011e8302000003021e82040f8b02010003020f8104040000030200800302061e002a0101000100
      (by decide) ⟨477, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block75 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨61,1,true⟩],829,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block74 (.nil))
      35 109 0x130e01162a01055b014eb704279d0500052d01279b04030400182d0138f5020000030238f4041cbb02010003021cba040415000c3a010f340100000003022da30401aa17230d080c23126e0206010c050100030216d10403002000110801030200800302060700420101000100
      (by decide) ⟨414, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block76 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block68 (.cons rankSevenRaisedFivePackedV2component_10Block66 (.nil)))
      22 147 0x20203d501df008202020302040d00113701050f01bb010006018d0107870200050801078604020000020208000910010b1c010302060003050005080103020200081001060401008002020600020206000000000d00050401030207004f13018f1d3a1725010e24090a0c00000001830d6d01180901081b6b02010c2300111701020203a9040106001b010100030204000500
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block77 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨59,2,true⟩],169,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 152 0x8390108018901085001041018320634360189011503010c0e0008018a01063901ff040103000a1901055001d30100062d01d201000c2d010c290106000200050d01a7040100000293070005080102920402000500090e010302020300070801030206000202008002020600163a4c3e160101190611060468240c030301120000000302072500050b01020201fb040106002f0101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block78 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨41,2,false⟩,⟨59,2,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block77 (.nil))
      23 175 0x2020202050500050101050901d0ba268b008206000601d601030204030005340100800200064e011bff040e8902010002020dff0403000f000a0c010e72010f5c01075001060c01a504010300062b01020205910401000002020700043227022f0601042f221701b424010e1c0005090101060081040006280104b5020000020204b40402000003020f00060401060002020080030206000302060d00220101000302040003020200020205000d00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block79 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨53,2,true⟩],229,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 116 0x30202000504010b26010c2a01053301ed0401000400100801082301051b01050601020202060003870700050801038602000e1b010700000002fb0600062301fa040200000500080a01020202020080030206000106008102d1100005080102d004020000020200800202060d003a0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block80 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨53,2,true⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block79 (.nil))
      24 98 0x765010e0c010c2601051a01054101071a01000002020be904010800101d01000007e7040005080107e602000d35010f0a0102020600020500051d01070100051d0104cf020005080104ce04020000020200800302060003020611002a0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block81 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨47,2,true⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 155 0x5c70200062301c6040200040017019801058f02000627018e01000c27011a35313006071b145c470a0b00074701058302000508010582040200050011540101ab0301ac1a36061009565706060e0006120129253f66370519114212120c06010e0f00090101053301d904010004000916010302020009100107080102020600020200800302060004ab020000020204aa040217003b0101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block82 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨47,2,true⟩],333,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block81 (.nil))
      32 110 0x2020ab10600090180011535010625010700010600810000000007ef0c0005290107ee040200000302020900082b01061d010b230106c3020005080106c2040204000a200103020202060500051201020100051201020205e904010000020200800302060f003c0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block83 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨41,1,false⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block82 (.nil))
      33 157 0x2024783049b008202023686049b00820000140006060108230145fb020000020245fa0423810c0005200122fd040404000620010201000b2a0129c90414e7020100020214e404030e000a2001020202000a16010638010eef04010000020200800302060003020700020207003b72441d0c0f0f0c2a0604030c230013190102020b9704010600270101090c010302020003020500030204000c00
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block84 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨43,1,true⟩],771,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 126 0x83101575e080a2402041e030318070c0d000701a501089b0200050801089a0200091d010b380107f30200061501f204020004000a4a01e10100062701e00100162701020206000106008107b90a00062301b801001a2301079d0200050801079c0402000500090e01030202020600020200800302060d003e0101000100
      (by decide) ⟨385, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block85 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨43,1,true⟩],679,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block84 (.nil))
      28 139 0x7210105040102020703000563010a8902000508010a8802000b77010b2e0102020600030500054e01099d0200060d019c04020000098d0700054101098c0402000500064901093b0148120f030c1b151a050506070c0d00090101051301e10401000002020700000008d50d0005080108d404020000020200800302060003020202061300340101000100
      (by decide) ⟨339, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block86 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨43,1,true⟩],615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block85 (.nil))
      22 123 0x84001063c01086f01123b170206180e1d0811102202010e0f000508010301000622010957010c9d040104000b21010b39010bd902000508010bd802000f43010c3701052b0106040106000202070500050101050d01ff040100000acd07000508010acc0402000002020080030206000302061100260101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block87 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨43,1,true⟩],549,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block86 (.nil))
      25 132 0x1c4d010a290107010005610110c502000501840110c40408a5020100020208a20404000f00082e01130c010302060003050005080100800200080a01030202020600020206005b0f5129050203240e1102010c1700090101052201c70406ed0202000034164a30023040010811000914010d9902000002020d9804020b00290101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block88 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨43,1,true⟩],463,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block87 (.nil))
      25 173 0x302000078bf060005310178be043ca505000531013c9f04040005001447010753012dd702000553012dd60416ef050005530116eb0404000500051601080a010301001216010506010604010600020200800600060401060100051b0119850200051b011984040cc70500051b010cc20200081b0114e70200051b0114e6040ad10500051b010ab3040400000302000013df020000020213de0409fd020100020209ef04041f002d0101000100
      (by decide) ⟨231, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block89 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨43,2,true⟩],997,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      46 13 0x32020103020200590101000100
      (by decide) ⟨498, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block90 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨43,2,true⟩],823,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block89 (.nil))
      48 13 0x300201030202005d0101000100
      (by decide) ⟨411, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block91 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨43,2,true⟩],647,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block90 (.nil))
      48 13 0x300201030202005d0101000100
      (by decide) ⟨323, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block92 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨43,3,false⟩],1023,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      40 106 0x2020af90400060e01f804020300051a01060c01d90100053f01061301c50100062501020203020a9906000512010a980200062f0103020202020500060e01ef040100000202030800060f01cb04010000030209b9020000020209b804020000030216004d0101000100
      (by decide) ⟨511, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block93 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨43,3,false⟩],883,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block92 (.nil))
      42 130 0x2020303000513010dbd0200063601020202020cdb020700052301da0402030006230103025701ac1b1514110d2062150a0e000b45010c87040100000307000520010bcf0200060d01ce040200000bc1020800052501c0040200000202030202020c180c0c0d373d780401b004010c1900090f0102020b8f040106004d0101000100
      (by decide) ⟨441, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block94 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨43,3,false⟩],739,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block93 (.nil))
      40 120 0x8730116a104010000352f0b02782c24280622092324010e150007660115cf020005130115ce02000a300112fd0200050e0112fc0200051d01071f0111b10200061f0110dd020005100110dc040204000610010201000510010fa9020006100102020302000002020eb504010000030210004d0101000100
      (by decide) ⟨369, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block95 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨43,3,false⟩],601,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block94 (.nil))
      40 130 0x20201dbd9020600050b01dbd80200086a0101979d040100000700081f014fcf02000629013d9b02000510013d9a04020400061a01020100051b012dfd0401040006320127d7040100000302030221970c000517012196040200000302020202020302000019b9020000020219b8040200000000020218c5040125004f0101000100
      (by decide) ⟨300, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block96 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨41,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block83 (.cons rankSevenRaisedFivePackedV2component_10Block65 (.cons rankSevenRaisedFivePackedV2component_10Block76 (.cons rankSevenRaisedFivePackedV2component_10Block75 (.cons rankSevenRaisedFivePackedV2component_10Block78 (.cons rankSevenRaisedFivePackedV2component_10Block80 (.nil)))))))
      23 194 0x20237c902c300820a00091401052401020203020405000b450105010007390105010005310102020503000601940182030244fe10fe00820900061f01030214c00fbe0082030204f4df10e1008211000e7f0121fa0ce0008203020c9b09f40082030205e99b10830082000019000e1f0108e79b0404b3e10700051f0104b3cd03000b1f0105310102b9f504019d850201000302019cfa0403000003020080030206000000001e00112001030204030007040102000302040500100101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block97 : (⟨[⟨3,2,true⟩,⟨5,4,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨193,1,false⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      9 87 0x80e0108100101c901c7008206000a20010a2c01008002001238010836010b1e0106220107140100800200072c010c38010920010a1e0101dd02010005000504010606010302060003020607000a010100030202000500
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block98 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨181,1,false⟩],183,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 128 0x30202000812010700000002870600095c01082e01eb020b018f040b6750110622090a0501e9020313000701010f4001054601956e01a5255b580e121414110110030e000000010600810000000001df02010020000936010e34010e120101dd0201000003020080030206000e00060601030206000302060700100101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block99 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨181,1,false⟩],183,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      11 98 0x71201f501000622010940010528010c3f0101f90201000006000d5c01f3040100000106008101ef0201000e00050401060601144c01080c0101d10203000526010c2c01101601030201cf04010000030200800302060003020613000e0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block100 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block97 (.nil))
      13 126 0x30201d101c800820800076f01f401d7008201d102010000030200800f000a37010c3d010700000001e5026d2301990b2b34461a050303020c0502001800060601063601094a0101060081000003020509000c2801070e0101e301d400820600080e010302060000000007000908010302020003020507000a0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block101 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨179,2,true⟩],181,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 198 0x10701ad1a1b5a4813366c012309093636351200097a010000028f0218077f111f3c0c510f54010a192004011005021800071001055a0101f9020100050007060103020302060001e10201892b3b10018d24180d06420a0501df02031b000b01010a5901900f130e23172407410f03120e1602222302120000000302070001060081000001e322000c38012f3502380924073f26051f21250101011000000042283e0925023308080323020c210009160101d302010000030200800302060d000e0101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block102 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block100 (.cons rankSevenRaisedFivePackedV2component_10Block99 (.cons rankSevenRaisedFivePackedV2component_10Block98 (.nil))))
      16 79 0x80e010302020300061901df01ce00820500055901050901091a0101ed02010005001332010812010106008101df020100000302008003020600030203020617001001010d04010302020000000600
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block103 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨173,2,false⟩],175,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 98 0x60c01029f020100050008160105008102850500064c01063a01054801eb02770f1d01902e02182769010a0501e9020313001601010c22010700000001ef06000c0e0101dd0201000003020080030206000302030206130014010100030205000500
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block104 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨167,2,true⟩],169,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 131 0xd3d0105008102b10201000800082d01f42c0a125c04366c3625113624130e0010000a2c0102950200061201064201055801f70201000400083e01e9020100000106008109001c0101091c010b2e010700000001fb020108000a1a0101e702041820411a6c2d0f0b020a05020000030200800302060003020302061f00180101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block105 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block102 (.cons rankSevenRaisedFivePackedV2component_10Block101 (.cons rankSevenRaisedFivePackedV2component_10Block103 (.nil))))
      19 158 0x30201c601bb06000508018501d40300097d01bf01e5008205000825013f1601932e1301be36120190010a0e00053c0107000000028106000d5e01ed0100156201135e010501000c5a01074e0101f401d000820600074201a701e0008201f507000c12010106008101e302010000030200800302060003020302061700080101091c01030202030005080103020500030202000202050b00080101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block106 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨163,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 76 0x170c010d2a013d342129043d1f3c0c010a0b000508010700000300051601028102000816010a2001030201ed04010000030200800302060010000606010302060003020607001a0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block107 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨163,1,true⟩],169,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 175 0x302000002db06000c0e0102c502000c35010f01eb060c222c183b303d312f30010e10000b7301000100061801bb0100051801a30201000005000c3601029d020005360197020701e902172602223e0c1402321e070e050295020300001900070a01073a01030206000400052601fd0401000002bc21292a7d070c020f1c63010c130005260103020700000001ef080005080101ee0402000003020302060001060081000003021400210101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block108 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block107 (.nil))
      22 137 0xb0601081e01bf02273f4f051e01a80d480212040d0c0502bd02031500080c0102a1020100050009060106730107000200050e01ff02010000010600810000000001f10201a25f0a154b3f341a177a0a0501ef1f000643010302030205050020010107230102f702571e256c302424180c010a0502f502030014000504010302060300060101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block109 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨163,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 141 0x170c010c33010f42010299022c041426011020100a061c0301010e050295020317000e31013e0299213a2923147f2b1212010c00001000073601030207030005490101ff0201000003020080030206000e000606010302060003020600053305390a010c7705080a00000003020700000001e50240140e1c1f20102020070c0506030e050230001f0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block110 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 207 0x30202000506010d0193013d5401019d06603048242a1e2301010e00110006019c0101050081000002dd02660d2a1d63181808240301010c0502db02031b000853011307038a241d0f0601ee0c010a0000001301b03020402060150e1d18090c1e0009730102b9020189402406613f09152b090a0502b702045042540d15202a49180f1907020e0504002500060601052e01060001060081029302019f01370d01284422481816030c05028f02030000030207000000028102010000030203022e000a0a0103020200270101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block111 : (⟨[⟨3,2,true⟩,⟨5,8,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      18 78 0x30202000f08010927017e131801e30630184830190a00000e00051801010600810000029908000e140107000000028102010000030200800302060003020302060001e702011c00210101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block112 : (⟨[⟨3,2,true⟩,⟨5,8,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block111 (.nil))
      22 75 0x30202c101db00820800083d01100801030200800302060700071a018301db00820500155501051701030202df02010600081201090e01050701072c010302020027010100030202000500
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block113 : (⟨[⟨3,2,true⟩,⟨5,6,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block112 (.cons rankSevenRaisedFivePackedV2component_10Block110 (.cons rankSevenRaisedFivePackedV2component_10Block109 (.nil))))
      20 136 0x506010d63010801ad2e01ad3b0624721b2624020c0000006d01961a5156313f1815010a1e00096301029b023d5b15261b20400c48010a05029911000a1b01028302201339141342120c44050a05028102030014000706010302030206000106008101e702301039252f1c1418161a010b0c18181402010101140502240023010100030202000500
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block114 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block105 (.cons rankSevenRaisedFivePackedV2component_10Block104 (.nil)))
      23 149 0x30201dc01c20600050801a301d90082050006019c0102ee01eb008206000708010935015101996c2e23384a1c0196010a0d00056c0107000000028f021c2c162001910c0b0d4818181817020e05021900060e01051401f902010000030200800302060003020302060001e102290315761601184c30080a030c0501df020328001d01011108010302050003020200000000000c00
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block115 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨157,1,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 131 0x1019f0d181d2d15190c0b01010c0e00090101053101c90401000400180c010d190102930200050801029202000f2701104001fb0100064001fa04020005380100800302060006000606010302060003020600331d018935310342061e1811020c000000001a0005040103020700000001e3020000030201e204021100230101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block116 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨157,1,true⟩],175,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 183 0x6680102df0206018f2803211113260731326d0c0502dd021130093f1d06010520233f092c1a010210050428000a300102d5020300053301d4040203000601960102b9026f272e446e27192f121002010c0502b7020315000c1e01093c01b10401000002ab0201000a000504010c410106005b0d15334f410a0830070a00000f000504010302070300092f01028d0401000001fd080005080101fc04020005000d060103020302060500090b01030202001d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block117 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨157,2,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 170 0xa480103b50201f93915203e0b192377190c010c0503b10201ae3212050e166c24170e170a01020e0503af02052a000d4501093901010500810000000002d902010c000823010105008102b5022601890101a834180e0442170d010c0502b30203001c0006060105350106000291020c6e303a01b4030c2424250a05028f0274065001801f04086407110b020c050400000106008101ff020100000302030203020538002a0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block118 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block115 (.nil))
      20 143 0x106008102cd020f36150d18090e2e26010a0502cb15000961010d5b01020f4901911b2403452448090515020e0000001101ad661d180c180c0c06124812130e230009500102950201000500082301fd021d0e76330405431d0b1b05010c0501fb02030015000706010302030206000106008101e5020188152336121a0b0919020a0501e302031e00250101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block119 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨157,1,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 197 0x1f621864511832480e0406010c0d000901df0102ed02115c221509320907090501020c0502001300180c010d120102ab020104000e3a01491001a65a14010f0315190a00000e00076201028f023022063307074230100e0a0404010e05028d02030000030200801d00070a0105310106000302060001f302416a22010f0f1908050b100e01020e0501f10262050f5e0c40310e110808010c0504000003020302070003020700000001e50225401b10283d0807092010010c0501e302034e00270101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block120 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨157,1,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 225 0x30207000105008108000501f101ef0100060801ee0402000e7d01097101070100064f01fd0201bc3c092e02233d3512020a0502fb024d077a14710c380847020a05041f00084101670c060c24650b42281a0c481e070e0000006e57571912018b635806030a1e0009780102d1020a0301ed163901930c0108010a0502001300060601054d0106007c4901cf08411d7201113721040c1000054a010700000002a502010000029102172801d20c1404180a3610100424090e05028f022c090197019625020908101816030c0504000034000602010e0e0103020200290101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block121 : (⟨[⟨3,2,true⟩,⟨5,8,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 54 0x30202000c01011008010a0e01ad01000c0e0102910201000003020080030206000302030206130006090103020703002d0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block122 : (⟨[⟨3,2,true⟩,⟨5,8,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block121 (.nil))
      24 67 0x8440103f1020008360106320102ff020006260102d30255018f018a2218465d1f17020a0502120006100102a7020100000293020100000302030210002d0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block123 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block119 (.cons rankSevenRaisedFivePackedV2component_10Block120 (.nil)))
      23 112 0x3010005500107010005730102f30201883d0c575318013710010a0502ef020314000d3201080c01af02010300081a01029302620188123d01d81a05040c010a050200130007060103020302060001f50201000001e7023701ba210b081135420b0e0a0501e5020320002b0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block124 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block118 (.cons rankSevenRaisedFivePackedV2component_10Block117 (.cons rankSevenRaisedFivePackedV2component_10Block116 (.cons rankSevenRaisedFivePackedV2component_10Block123 (.cons rankSevenRaisedFivePackedV2component_10Block122 (.nil))))))
      18 164 0x30202ee01e1008208000647010302000004000d0801077a01800302060002ad02010900051e019301e100820500050101140186010801820107240107000c1020770f656a0c26221c0205020e11000509010106008104000a520103ad04010005000512010399020104000528010724010000000002f9021d01a62b2424130f2602031f2447020e0502f50203001d000504010302060300100101050401030202000400
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block125 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨151,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 120 0x170c010d190102a7020300052401a604020300102401096301073801028b0401000003020080030206000e00060601030206000302060034071d0b020b18181811070c0c010e1700062501071d0101ef040100001b014601a43105363e2e01101002020e000000001a000504010302070300260101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block126 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨151,2,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 257 0x1d2509386704292f01920b01040d000636014e0424071b242701930c130a0c00080a0102070200071d01038d020100000b31019b1a1901653d1224121001020e16000901cb0102ed02221a0e2c1236010b0c18042a01020e0502e70203000002df02547e105033226b1212010a0502dd022a195136313b2722041a06010c0502db0205000003020642000d350102ab020104000a230107000000028f0268035c3f1404110f040a02010c05028d0203001a0007060103020302060001f30218313239060a0831080501f1021811010c17181127040d0a050400000106008101e5023407122b171918102c180c180c0802010101120501e3020344002b0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block127 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨151,1,true⟩],175,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 205 0x381020e01953b6112431710080c3c0d0c0502ff020316000c7c010a01a10102f50200065501f40100055501d30214600b0d2101a471111a0a012202010e0502d1020317000a41014f018e0c4d1b332209011410490c000000117d0182671704013708010a1d0009760102cb0200062501ca0402000002c30201000a000504010c4101060002a1020500052401a0040200007b0d4a251f02073b060222010c1200050c010700010600810600062c01028d0401000500130601030203020605000d0f01030202001d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block128 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨151,2,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 195 0x101d0104ab020005080104aa0402000003020800062801060101050801eb040103000733010f6a0101050081000002fb02125c05280d236517695f010804010e0502f51b000a3d0116110196161d110701071e4736019c03020210130009670102cf0212133e12041b174923183a1a0b0d0b02100502cb0203001a00060601053601060003020700000002a5020100000291022001c64023703d02150d030a05028f02560f4310671a2d0a540424010c050400000302030203020539002e0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block129 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block128 (.cons rankSevenRaisedFivePackedV2component_10Block127 (.nil)))
      15 206 0x7b3118061d1809030b1306310b060502100000006b15200523110187091720170a0c000024000701a601512c22401948160b02012b420c00000002d53019170f0d62420f15030603010e000000002400102b01071b01049d04010000075b01f037081014140f190c010c1400060c01020700000400082101e1010005330103e00402000001cc2862315115592a01830e0a0000001600052501c9027d3a01a24e2e1730251112180309010e050214000514010710010000000003a102010009000504010302060300120101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block130 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨151,1,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 143 0x10600810393060005080103920402000500180c01051201093a01c30100081e010c7c01030207030005740102a30201040018540102830201790181080808170910010a0502810203000001f3026b5e025f1d091b05060208010c0501f10209019e0710200a09080510070108010e05040000030200800302060046000606010302060003020607002c0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block131 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨151,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 221 0x506010d018201494902bb0c0403710c600b010c00055301052701af019d132d20142c142c20180601021013000a01bc01a50100060801a404020300083c010764046601d05348231405222c06010e000000029f261d591707061e601808010c21000901850101050081000002ef0201000b00060601055101060100083f01bd025f5a0a056701191c1201301007020e0502b902110181018e50083b1714040e08010c0504000001b6686601813b361117502b0a35000528010700000002a5020100000a000602010302028d0201060010120103020200250101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block132 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block130 (.nil))
      27 143 0x1a92922019a01a336090b2424100209070201101400090101050d01c504010000039b07000608019a04020300071c01123401c901000a3a0102a7027e0183127c050135020d0202010c0502a5020316000e1c010106008102850201000001f50201000f00070601030203020605002c01010608010207020005100103bd020000030203bc04020b00070101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block133 : (⟨[⟨3,2,true⟩,⟨5,8,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 72 0x3020200090e01bf0100060e01070100064c01950201000400100801090e0102c502000e14010700000002a502010800161401030200800302060003020302060d00320101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block134 : (⟨[⟨3,2,true⟩,⟨5,8,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block133 (.nil))
      26 85 0x302030213029c40200d2a3b2f182720010c12000b2101058f0223547727170a1b0a1b0602010c0502000014000c3301051101050f0105160105090103020200090f0102a702010000030203020a00310101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block135 : (⟨[⟨3,2,true⟩,⟨5,6,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block132 (.cons rankSevenRaisedFivePackedV2component_10Block131 (.cons rankSevenRaisedFivePackedV2component_10Block134 (.nil))))
      20 133 0x30203be01e800820800096101bf0100050601950201000400100801080b01062e01008003020600030202a301e800820e00100101115b010557010302030203020707000b43010589040100000302070001967524030b096b01850c48180d0c190005090101050081040006110104b5020000030204b404020b000d010100030202000500
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block136 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨149,2,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 159 0x1060081039d02430c1f0315530d2d03010a0503990203170005018f01066d01f902361a1b0f0510243c0c010a0502f502030013001008010b4e01000002b304000c3c01057f230626150d20045a12190b241e040201120000004c1c4e192f1b09072b13032301010e25000933010295020006140100800302060003020302060001f70201000003020700000001e902010000010600812200290101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block137 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨149,2,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 132 0x6019f01091401c7040100040007450106018901030204810405000841010c3b010541010387022b55121e081c0d2f306d0a050385020313000a1601010500810000000002d90201000d00060601052801060002ad02010000010500810297021d01f42f0d5c0317131d0124010c0502950203000024000a0201030202003b0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block138 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨149,2,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 123 0x3020200051501d9020200051001d8040200000302070006018601030203a904010007001008010a2101d30247346809011808283017010c0c010e0502d1020316000a0e0102af020012240101060081028b0600060c010700000001fb0201000900050e0106060103020600030200800302060b00340101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block139 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block124 (.cons rankSevenRaisedFivePackedV2component_10Block114 (.cons rankSevenRaisedFivePackedV2component_10Block113 (.cons rankSevenRaisedFivePackedV2component_10Block108 (.cons rankSevenRaisedFivePackedV2component_10Block106 (.cons rankSevenRaisedFivePackedV2component_10Block135 (.cons rankSevenRaisedFivePackedV2component_10Block129 (.cons rankSevenRaisedFivePackedV2component_10Block126 (.cons rankSevenRaisedFivePackedV2component_10Block125 (.nil))))))))))
      24 135 0x196325134f160e5a1213351b08020e0f000b01010508018704020007730107010007610102e7020300051401e6040203001578010606010d40010285020e4c6d020a0d174b01060a050c050212000820013b4d41667205180748010a0b000536010700000001ef0201000900070601030203020605001e010105040103020203000a0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block140 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block139 (.cons rankSevenRaisedFivePackedV2component_10Block136 (.cons rankSevenRaisedFivePackedV2component_10Block137 (.cons rankSevenRaisedFivePackedV2component_10Block138 (.nil)))))
      17 223 0x30202aa01d2008203020a00050a0109018f010401000736010401000a01e1010501d90101df01b60082030202bd01d90082030201d601b200820302049a01ec00821e00084f0106df028100822b019b020185382101be1d350110011500081601380b322301f73f0190010f15121101010e11001130010497040104000c600103020902973704422f01b51e0a030a0f00090101083c0105ab040104000815011e3501814b120d212b01240a0c00071d01070000000400071101cd020000030203cc04020a0005010105080103020500030202000202050b00060101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block141 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨131,2,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 172 0x140c010e01990107010005019d01053101ad010005080103ac040204000a2c0122232401241a402b0b011b08120f020210110005080107010005018b01030202f504010600103e0102c10201872a0b0513192818062907020c0502bd0203000002a9020289171924010406032d0b010d0c0502a50203002f000b0e010b080109230101060081028f022c156437120a0414300c0c010c05028d02030000030200800302062200360101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block142 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨131,2,true⟩],173,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 93 0x506010b3501010500810400086a01030204e7040106000a1701000003fd0400060801fc0402000400060601052501060100050e010519019f040100000105008102f90b0005080102f804020000060016020103020200430101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block143 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨131,2,true⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block141 (.nil))
      17 101 0xc0a010b0c0180010006040106000302000006a3080005340106a2040200005f0180363023122f073006070c0c000000170006210103020703000d2d01059d0200050801059c040300050d0107010005100104c3020000030204c204020b00150101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block144 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨131,2,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 131 0xc08010f71010000000300051501ed0402000c4b01a7010005080103a6040204000c3601054601e5027601bb21190a1c180f09190a0502e1023c3d1a117a34237f02030a0504000002c7020125000c3501030206030011270102a70201af019017045717180402010a0502a502030016000908010302008003020607003a0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block145 : (⟨[⟨3,2,true⟩,⟨5,6,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨131,2,false⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block144 (.nil))
      19 147 0x30203c401f800820302029901cb008203021ed3028900820019000501a201030100055f01229d0200080a0110a5040104000620010afb0200063a01098b02a4008206000f010109060107080180030206000302070006480108a9040100000302000006c90c0005080106c804030005110103010009130105bf020300051e01be040203001701010003020500030202000900
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block146 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨127,1,true⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 101 0xe4f01096701d50100066701d40402000017010765061618025e030a0000003a01071b3c011e070b190a1e00090101053b01b904010300103b01070c01192501029d0200050801029c0402000500090c010608010080030206000302060900260101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block147 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨127,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block146 (.nil))
      16 65 0x170c01182901061d01d10100062701d0040200051f01008003020600030206000000000d0005040103020700000003910200000302039004021100150101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block148 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨127,2,false⟩],173,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 183 0x30204a9040700060e01060a01f3020100000500075501050101053301dd0401000003a90201d802082a220202110328060226150506021c1c0c0403160503a5020325000717019b0202000554019a04020000038d020100000b000c48010700000002dd020000030202dc0402000002bf0239180b30480c0e1618040d0501020e0502bd02730201171b150101161c1f0c01010e050438000d1e010d120102a1020100050007060103020302060500340101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block149 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨127,1,true⟩],131,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block147 (.nil))
      22 132 0x3020302008006001c0e010810010604010080030206000302060007d30c00060f01d204020000000007ab020a00052c01aa0403df020100030203d504040d00060c01068f04010400095301f70401000400190c01000000030005040103020700110801f026222424180c09050d09010e1400171d010302058504010600170101000100
      (by decide) ⟨65, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block150 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨127,1,true⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 92 0x302070300050101050801930402001a2401084901e70201000400180601070c0102ad02010000030203020600018d711f0f4a1e154635250b540b020e1c000536010700000002a502010800240101080a0103020200070101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block151 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨127,1,true⟩],179,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block150 (.nil))
      16 154 0x3020200086d01053601e30402000d79015916612b0191490c0c1c30142405080e1000083401073b0105b5020005080105b4040200050005250104cb020300052c01ca040203000a32010001000648010b44010c400104af0401000004990201000b00050401060601030206000302060028125512040557074f031a0b0c15000510010700030204000a1001030203c104010600150101000100
      (by decide) ⟨89, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block152 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨127,2,false⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 201 0x3021a0300065e011ad2040300060701ad01000508010eac020006110100000a8704000508010a86040204000d58010932010d095a5c45602f01932e4f0507010202011012000b01910105d3020005080105d2040204000a1a01010500810400063e01030204c304010007000606010552010600252855134836110333160d4801010e00000002975a4c0c36050c182542030219160101102600050101091301cf020200050e01ce040200000105008109000508019d04010000030203020302050c00300101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block153 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨127,1,false⟩],131,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block151 (.cons rankSevenRaisedFivePackedV2component_10Block152 (.nil)))
      21 191 0x30203020605000901c301239f02000e01960117a5020005080117a4020006710108019c01168304023e034d07390e011812361008010e05010003020b8104031b00050701063b010da80200082a010cf302000519010cf20406bb020100030206b904040e00050701c50100061101c40402030006390109a9020005080109a80402000003020800062d01089d0200072d010729013c0e01e9550b2a062907240c010c0e000b0101050801df040100040005040103020603001c0101000100
      (by decide) ⟨65, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block154 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨127,1,true⟩],199,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 149 0x95f01053d0102fd0201d0060a270f1010080401010101010e0502fb021f11533c120e010f0c0201020c050400006e01a13c06132f420708320007510101060081000002db02010a00105a01205001401b01b71c1107390f1d130c0902020e00000003020700000002b70209181e3f1f2d2203080502b30203002b001b0c01008002000604010600030203020607002a0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block155 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨127,1,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block154 (.nil))
      20 190 0x3020200062801088704010000000007df020b000501b401de0402000006bf020800050c01be04020300086f0106a50401000500180c010d570114196102137116200c23190c0c0d00051201315d332c290530120644400b01010e0f000715010c3c1a0190145a2826120618010c0e00080101072c01049d040104000e3b0141151a01180124041f151801020d09010101121300060a0102070200071f0103c9020005080103c80402000003020080030206000302061100200101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block156 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨127,2,false⟩],181,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 186 0x3020000000500053a0104af04010400091301d70100060801d6040203000e67011a1c03a509020e090b454b360c05020e1000096f01038502181801ee1f06460d0f0915031404010e0502ff0203000002e30202a21601250a1b101d46030a0502e102301639019c0119323015281c050c0502dd020540001a4601018b63627359171f75240a0a00000003020700000002bd0227011301884601891e180c0b20120c0502b90203002d0019060103020302060500380101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block157 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨127,1,true⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 192 0x1101d801837164462a4102010a000e00063c011c01a616264f5f6c6c421e08050c0000001101a60256401f0b440a0820201c0202011023000f01af010489040300056f01070004ad0d0182152447160f080000007506350211095e08293501020c1d00075a01010500810400057901cd0100060801cc040203000b2401930202a50c09013610100355080c143807010110050391020300001b00080201030202cb040006080102c302010000030208002201010c0e01030202000b0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block158 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨127,1,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block157 (.nil))
      22 128 0x302000001a4bf070005320101a4be0452a10201000302529f040400000302130008410103021a910401000003020a00062f010ed902000508010ed802000f5c010d2b010627010c490106ef020005080106ee02000e25010700030207050009210105a5020005080105a4040200050007060103020302060500240101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block159 : (⟨[⟨3,2,true⟩,⟨5,8,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨127,1,true⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 86 0x3020703000c01010f2601080c01ff0100060c010700000002dd06000e3d0114370101db5c461c14170f230b0c29070c080401101200072a0102b9020100050013080100800302060003020302060b00300101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block160 : (⟨[⟨3,2,true⟩,⟨5,8,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨127,1,false⟩],137,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 106 0x30201ddf30500050e0101ddf2040200001ba102000003021ba0040200000f850201001900060601051e010600030206f90201942a50018201942c0419080506f7020318000a240105a90200081601048d0201040008120103cf02010000030203020a00330101000100
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block161 : (⟨[⟨3,2,true⟩,⟨5,10,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 74 0x302138e028f00820302020b00050a010806010b1901090101100801090e0104a102010400090b010648010080020006060103020600030202fd028f00820c0031010100030202000500
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block162 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block155 (.cons rankSevenRaisedFivePackedV2component_10Block156 (.cons rankSevenRaisedFivePackedV2component_10Block158 (.nil))))
      20 119 0x30203020405000501010538010f3c01065a010b9b04010400061101089f0200050801089e0200061101000006cf040005080106ce040204000a3001092e011e01010d0a01030206000400060801008003020600030206000a00050f01f70401000000000aa702000003020aa604021200110101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block163 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block153 (.cons rankSevenRaisedFivePackedV2component_10Block149 (.cons rankSevenRaisedFivePackedV2component_10Block148 (.nil))))
      22 134 0x825010a1f0108150108fd020005080108fc040300062601076801000007e5020500053201e4040200050d01010600810000069d0209000546019c040200003601e3051d29472004012f061002010e00000000190005040103020703000b290105a1020000030205a0040200000000030204f104010016000504010302060300220101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block164 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block140 (.cons rankSevenRaisedFivePackedV2component_10Block145 (.cons rankSevenRaisedFivePackedV2component_10Block143 (.cons rankSevenRaisedFivePackedV2component_10Block142 (.nil)))))
      25 128 0x3020200056801090e010ecb0200060e01066c0109f70401040006460101b81901a30d35018a1a163a270a0e000514010a5e0f68220a04540c342c2c04010e0f0013250107d5020005080107d40402000500052e010601001801010908010a0c010c120102d301d8008203020800080801030205000302020700080101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block165 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block164 (.cons rankSevenRaisedFivePackedV2component_10Block163 (.cons rankSevenRaisedFivePackedV2component_10Block162 (.cons rankSevenRaisedFivePackedV2component_10Block161 (.cons rankSevenRaisedFivePackedV2component_10Block160 (.cons rankSevenRaisedFivePackedV2component_10Block159 (.nil)))))))
      29 82 0x30202000806010b3a01050a010abd0200080a0107eb0200073c010006ad0201771c010a221e1602090a050200120010080111160104a102010000030200800302060d002a01010d04010302020000000600
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block166 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨113,2,true⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 128 0x4910200050801049002000613010700000003d3020700052801d2040203000c28010b08010d6601039304010005001008010544010a06010302030206001b0c02920914486c05020c0a000000028b03081d6b261a070c2b12010c2300080101061201cb01000e1201030202c304010000030200800302060f00380101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block167 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨113,2,true⟩],211,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 77 0x3401a33214373e283d23010c010c0000001100062e010a580106cf020005080106ce02000613010000000005b9060005080105b8040200000600260201030202d902d100820800450101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block168 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨113,2,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block166 (.nil))
      20 148 0x2fa9f0700052c0102fa9e0401bd9f020100030201bd8f04041100060e01000003021cdb04010009000535010fbd02000508010fbc0402000500180c01091d01064901000007850400050801078402000c300101531f1501093f3001891f24010c0e00052701010600810000000005b10a0005080105b004020000030200800302060003020302061300240101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block169 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨113,2,true⟩],227,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 173 0xa0e01134101057d01700e033901c32101f63c120e04010c0f000901b20103cd020005080103cc04020005001008010b6301065d01056101f1021a1b65146a340d0f24600c010c0502ef12000c38011201c9131c683e1359353759140c00000003020700000002e702400e406919111b0948302b0301020e0502e1020300003000080a010302030200800302060002c10216041918592f07290c0c28130d010e0502bd02032100390101000100
      (by decide) ⟨113, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block170 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨113,2,false⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block169 (.nil))
      27 165 0x30100050f013ce104010400050701fb010005080111fa02000621010ebc02e4008206000c01aa0127bf020005080127be040200050010080111160109db02000e160106310106e9040100000302008003020600030203020600347a1001bd1a31016c12152124180a0201102600070101052601f70401000066019659472103037b241d073612010e150009140104a1020000030204a004020b002d010100030205000500
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block171 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨113,2,false⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 138 0x20201ac0192008208000a018501065501018d018b008206000e018f014d01872a12030c0a0c260d5c0201010e10000578010700000001ad0201000001a90203157630370315110c019611020c0501a70203000022000e340106260102020600020500112a01019b02010000020200800a00080a0102020302060003020609000e010100030205000500
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block172 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block165 (.cons rankSevenRaisedFivePackedV2component_10Block171 (.cons rankSevenRaisedFivePackedV2component_10Block168 (.cons rankSevenRaisedFivePackedV2component_10Block167 (.cons rankSevenRaisedFivePackedV2component_10Block170 (.nil))))))
      22 122 0x30203ff029f0082030202ba01ec008203022a8c02bc00821800136f01a302ad008205000506010b170113c1020005080113c0040204000a14010632010ac3040300054001063e010f50011344010302050300070401020003020500019108001014010202018f02010007000504010302060300120101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block173 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨107,2,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      18 113 0xa510101ed02374e1220642179060c010a0501e9020313000c200101b70211192e365e3e2d0f072f180c12010e0502001500060e0105100106040106000302040008280115019103019a1a0c2c2d0901aa0a094809010f1300071401019d02010005000504010202060300180101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block174 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨107,2,true⟩],227,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 121 0xa0e01142601010600810400055301f904010004001008010b580108520106000833246c1d2115360a1a7e010c00000001ab134336361220046c010a1e000901010515018d040103000b15018301000508010382040204000a1c01030202000a1201030202d504010000030200800302060f003c0101000100
      (by decide) ⟨113, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block175 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨107,2,true⟩],199,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      40 49 0x3020302060500090e010bbb0200060e0100000000030208ad040100000c0029020102039802f1008207004d0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block176 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨107,2,true⟩],163,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block174 (.nil))
      24 188 0xddec103000560010ddec00406efaf020100030206efa00404001200180c01091e010837010080020006019c010ce5040104000a1d010619010000089b0400050801089a04030005320100800200060601030206000302070001914e1113061318530c06051f48010e18000b480105cf020000030205ce040200002945131f2105621c64086c010c0000003f364f14481313340f040a280007150144050b20111a018021302a0c070c0e000d1301030204df04010600270101000100
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block177 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨107,2,true⟩],241,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 188 0x3023601e64c271b580524482424180c010e12000901d50104d7020005080104d604020005001008010b1e01083201060100061a01c501000e1a0107010007018601030203b5040106000a2e01030202000d2401fd02113601866f22302b1d0c0a02010c0502fb0203000003020080030206000106008102e7021801983e019305180f173000052801e10203000002df0201b11b0d0c503123143d0101020c0502dd027f090b0185370b2d0602010a0502db02052b00390101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block178 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨107,2,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block177 (.nil))
      25 124 0x3020302030214ef038700820c000501011101960119dd020005080119dc040204000616010c1c010c8d020014550106390107990401000001ff14762846087b2a0812362513000614015b5301d3200193122424034201030c0f000f3401030205eb04010007000b0e010c08010302008003020607002e0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block179 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨107,2,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block173 (.cons rankSevenRaisedFivePackedV2component_10Block176 (.cons rankSevenRaisedFivePackedV2component_10Block175 (.cons rankSevenRaisedFivePackedV2component_10Block178 (.nil)))))
      15 111 0x302049902af0082030202be01f90082030268f602d800821800073201052e01030100075a01061e0120a90401000003020302060b00145a01050e01063201062e01008002000e0e01020200800400050a0105100106040106000302020206000202060b0016010100030202000500
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block180 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block172 (.nil))
      16 114 0x30205d202bd0082020201de019500820202008014000a1a0101a3020100000202008003020600020203020613000d01010619010302020300053a0103020200091001050101008202000a1601020201df01960082080006060103020400030202000302040b000504010202050000000600
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block181 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,2,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 96 0x30201f5020a391939081213210f0324030c0501f10203000019000a4801074601050c0101db020009220106360105040102020700000001b30201000001ad0201001100060e0105100106040106000302020206000202060b00180101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block182 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨103,2,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 147 0x2a9020c361128021f37162201a40c0402010e0502a5020300001a0013490183023f0e095b0a28674d30070a050281020312000a180101cd020100000106008101c50201000f00060e010510010604010600030300050a0106060102020600020206005a3608131e1b3c121d4f33040c0000001c3f05372f0c0647292011250f040e27000b0f0101a3020104001f0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block183 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block182 (.nil))
      18 178 0x30202a1025b26040b19340502180d0a05029b0203000017001601840101fd022930091808376f0701020a0501fb020313000a4d0101c9020005080101c8040200000202250e1416320111010c015f25080a0e0000002723022d35170444082300095c0101c102021b131d143a123139030a0502001100060401071801050401050c01030100090c0103020202020206000202060001a10216083e250f040801270108010c05019d02032100210101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block184 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,true⟩],265,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 166 0x30202000a6601095c01bf020200054301be0100106a011a48131805160f0914030d0205080e00086b010288453e0c3f07060e091c0a0c0008010107560103af040104000a2701060a010c190102f9020300052f01f80402000003020080030206000302060001931a0c140636060c0b0e0a190c010e21000e2001e104010000260b300d04073c0c05171a130c1200050801070100050b01030202db040106002b0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block185 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,true⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block184 (.nil))
      19 92 0x26002201208160146131e18070f0201101100075101074f010901820105d9020005080105d80200124901233f0105040103020700000004cb080005080104ca0402000500150c010608010080030206000302060900200101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block186 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,2,false⟩],235,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 141 0x581020300054101060004ed040005080104ec0402000500180601061801062601082401d101000a24013d08193e2e23623524010a0b00050801070000000400050801c10401000005000708010201000613010387020006080186040200051d010302060300050e01051101ed0401030006110102e7020000030202e6040200000106008111003b0101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block187 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,2,false⟩],175,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block186 (.nil))
      21 177 0x33a9020005080133a8040204000e6701253508201818085c071d0f11100e02011000057b01062d010d71011ff7040100000fbd08000508010fbc040204000c2001060a010da90200084e010bdf0200074e01074a01064401000007cf040005460107ce0402000001fc0123030d17240511052a23130c04031018000901010512018d040100000500051701eb0401030006170103020302060005b1080005080105b0040200000302060900240101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block188 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,3,false⟩,⟨103,1,true⟩],283,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 124 0x1ca1d018a018d030d172741040c250c10000b019401030204f50405000b7001084601070100057001048702000b5401dd0100054801d1026c01490a60223d011c2e16010c0503cf023c38311b3408162b1f010a0503cd02052300072201131c010106008103a102010009000d0601030203020605003a0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block189 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨103,1,true⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block188 (.nil))
      26 132 0x301000511010c9304010400064a010be70200054e010be60405f5020100030205f304040e001c440101ab4e57022e1a28726b030a0c000751010a5c010881020005080108800402000500180601072801374742354c0e2a0c213c27195102240d1011000b360105950401000003020302060b00210101080a0103020200070101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block190 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,false⟩],171,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block185 (.cons rankSevenRaisedFivePackedV2component_10Block187 (.nil)))
      23 205 0x646010b0c010f018901000019b30400050f0119b2040200000000178f0200000302178e040bc914000553010bc7040404000e53016d0115046c63100b121f290b00056d0101af424a4602201801080a00070101071001fb04010300061a01064a010bbf0405e30500055c0105df0403000003020080030206000e0006060103020600030206000163093016092e0d09460a13000512015f05440d34150324484f41010c00000000110005040103020703000b1b01030206fd0403c1020100030203be040310001d0101000100
      (by decide) ⟨85, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block191 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,true⟩],265,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 131 0x30202000a23010819010401000675010401000d7501061a0107000000000500061c01f1040103000c5701081201052a01a9040103000a3b014d036d01019a0c2a0a0e28140d0c0e00073a01038d02000611018c040200000106008103850b0005080103840402000500050e0106060103020600030200800302060b00340101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block192 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,true⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block191 (.nil))
      21 94 0x3020302008000000000030209cf040100110009040103020703000d01800107ab020005080107aa0200124301070c011b2d0107010005350105cb020005080105ca0402000500150c010608010080030206000302060900240101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block193 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,2,false⟩],263,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 119 0x12019101049f020300052c019e040203000a2c010f667c5e2443220724241c2501040201101100060101072c01048902000c46010624016747751a1a250753651a0a0b0005080107000200071a01bb0100091a01060a019b040100000500050801930401000400130601030203020605003a0101000100
      (by decide) ⟨131, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block194 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,2,false⟩],181,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block193 (.nil))
      25 83 0x51001051a011bff040104000e2b0106390103020aef040100000302000008850e00050801088404020005001206010b1f0108200105ff020005080105fe040200050007060103020302060500300101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block195 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨103,1,true⟩],225,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      42 117 0x815010bd702000508010bd6040204000a5d01070c01bd0401030006019f010302068b040500093d0104e902290101b11b325020401808401404090e0504e502030000030204af02028b5a5701c4045b2101080504ad02030000049d020100003700060201030202004d0101000302000000000700
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block196 : (⟨[⟨3,2,true⟩,⟨5,8,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,true⟩],243,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 98 0xf08010b45010c6b010701000514010000048904000c39010106008103f5020197290a3d271804240c1020010c050217000c2c01090e01ad01000d14018f0100050601870201000400050e0106060103020600030200800302060b00400101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block197 : (⟨[⟨3,2,true⟩,⟨5,8,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨103,1,false⟩],181,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block196 (.nil))
      25 120 0x30203a6cb050005090103a6ca0300081901081f0115d9020005080115d80403001446010009e3023d0184312e0c65060509e10203000003020700010600810000000007b5020c019015460901a00301040602010c05020034000b0e010c0801030200800302060700090d0105d102010400290101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block198 : (⟨[⟨3,2,true⟩,⟨5,8,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block197 (.nil))
      16 114 0x5480182030211ea02e900820900065201030100066801b28f0403000b0e0115dd02010000030200800302060d0005490106010006200107b402e90082000000000a00183801030257e30400050d0157e20402000016e5080005080116e404020000030203020a0013010100030202000500
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block199 : (⟨[⟨3,2,true⟩,⟨5,6,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block198 (.cons rankSevenRaisedFivePackedV2component_10Block194 (.cons rankSevenRaisedFivePackedV2component_10Block192 (.cons rankSevenRaisedFivePackedV2component_10Block195 (.nil)))))
      14 97 0x3020200082f014d8f0200065401061f0116810200000302168004020b000d010109250101fded047ef902010003027ef604030f00101a0106320114fd0401000003020080030206000e0006060103020600030206070014010100030202000500
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block200 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block183 (.cons rankSevenRaisedFivePackedV2component_10Block181 (.nil)))
      17 72 0x80801123e01060002000748010b0801091801053401020201af040100000202020200800e000c0e01020203020600030700050a0100800302020206000202060b001c0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block201 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block200 (.cons rankSevenRaisedFivePackedV2component_10Block199 (.cons rankSevenRaisedFivePackedV2component_10Block190 (.cons rankSevenRaisedFivePackedV2component_10Block189 (.nil)))))
      16 112 0x7510105360118e50200081001067d010ddd0401000500052f010302050300115a0101a3cb030005090101a3ca0402000007000a0a010604010600030214890600051101148804020400061b011391020000030213900409cd020100030209c804041500130101050401030202000400
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block202 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨101,2,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 162 0x20202bb040100000a000d680106720191020d2f100b6e1b342733130a05028f020914200b1e0f2d721e26582202130e05028d020525000a240101d50201a9073d0f192e010d04140a0501d31200054501cd0201000400060e01051001060401060003020400090e01ad02010004000504010202060001a9027d1e2b042d17010321040a0501a702030000010600811d00060a0101a102010400230101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block203 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨101,2,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      18 163 0xa25440424070c160905060924030e000000790b2f03222424165501120f03010e21000a0101050401030207000a12261e03012606520c06010c11000d018f01029502023a33090607043302030a05028f02030014000e1e01070e010e44010c200101b9020430121a0e01510101010a050200000202020200801800050a010510010604010600030202020600080006080100800202060002020609001e0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block204 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨101,2,true⟩],243,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 91 0xf0801116e01094601ff01000d5001ed0100061f01ec040203000c3b01093101a7020200051201a604020300091c01060a0189040100000000030203810401000e00050e0106060103020600030200800302060b00400101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block205 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨101,2,true⟩],211,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      43 43 0x30240c10600060e0100000000030214eb040100000c002f02010203ee039b00820700530101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block206 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨101,2,true⟩],265,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 121 0x30202000a7c01165a6b1e4e018506480c064a422a130e100007018e0104df020300051201de040203000e2e0104c302000e38010d1201e50100081c01093001bf0401000400062601b504010004000b0e01060801008003020605000710010508018b04010000030203020600010600810f003f0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block207 : (⟨[⟨3,2,true⟩,⟨5,6,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨101,2,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block206 (.nil))
      28 138 0x30204a202c10082030202bc0288008203026ad402fd008218000801d60103023ddd03b70082030200800c000818015bf3040104000f2901054a010ef1040104000642010a8502000508010a84040204000c4501143f012468019540224226060506174b0c0e00070c010c52010783040100050011080103020080030206070032010100030202000500
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block208 : (⟨[⟨3,2,true⟩,⟨5,4,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨101,2,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block207 (.cons rankSevenRaisedFivePackedV2component_10Block204 (.cons rankSevenRaisedFivePackedV2component_10Block205 (.nil))))
      27 132 0x300054d01019abd0300054c01019abc044d9f02010003024d9e04040f00121e0100800200064b0113f502000c4b010d47010009b3030005080109b204020005000546017f4a3a08242815137c1002010c0d00116201079904010005000b0e010e0801008003020600030207090009320105c1040104002b010100030202000500
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block209 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 129 0x142601086e010758010b08010c280100000003000504010302070300076601020201c3040100000202020200800e00050e01091c0103020600030500070e0103020200081001060401008002020600020206003d0b450307020f09090f0f15000510013210200c0606071b0c1802010c0d00090d01019d020104001f0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block210 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,2,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 233 0x30202a102022829023f19122b09120208180202011005029b0224471f01080b05110203311001020e050400002d000a018b0107018901051f0101fd0243180c1b24270624360c010202020e0501fb15000c52013d1e0401091508040648041a06010e00000002020700000001c70210121e01170e1e05080e01010c0501c502030000020201c10224461f0101050403130a071d24010e0501bf0203004900060e01051001060401060003020400082401700913112015060a352d1a011a020e0f0007230101a302010005000504010202060001a10207164c261f0b010108050212001f0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block211 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨97,1,true⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 190 0x30202a9022f20551b0f15271d03020a0502a5020315000a3c011c292106613c1309130606010c0005560105060111018a01e30401030005018201db0201000005000a0c0102020200050401050c010302020008350103020d190d27540f5322405c03040c000000030c018908722e560b01010a1e00094c0101b5020100050005040102020600081656018066481224120a3e3018010e14000601010504010202070000000600070a01b10100060a01020201a9040106001d0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block212 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨97,2,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      18 199 0x2625051d047b124751594950020d000000581a71183d0b291849070a1c000a5d01df0201000400060e01051001060401060003020400090e01b902010004000504010202060001b31b021c1f03340239332412125a0334100000002724740331053f63114936490c2600070101051501b50212511e0c0d3b1f2a080501b302030000000001ac3a5f237b2b18370f040a00002200102501ad020100001701d4133c114137120901b5190a1c0d00000000190005040103020700000001a702010a00190101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block213 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨97,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block212 (.nil))
      15 173 0x5522404133501d86d4514020f01010e1000090101052901c70401000005000740010504010202070001050081000900085301930100050d0103920402000002eb020000020202ea04021100051c0107180106040106000202000002b30201000b000504010302060000000d15205601d20c623f01490a120007300103020700000001e902462824070d230f59070a02010c0501e50212056c09172d240d0a0602010c05042900130101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block214 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block213 (.cons rankSevenRaisedFivePackedV2component_10Block211 (.nil)))
      14 146 0x20203b30400065d01b20402000005000a01890130100e590d7e4e02220903010c00051c01064f01054b012b2e0c2319210201273708070c0d000618010200020005040103020703000d4d010383020000020203820402000003024c1516331d06280902040a1a00050801070100052001020202dd0401000700070401060003020302020206000202060d000c0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block215 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩],313,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 99 0x6701a9072e3e2b210f050303070c0e000601010a2401e50100142e0107000302070000000800070a01bf0401000400063601b504010004000c16010d2a0100800200121e010508018b0401000400070a01060601030206000302060700280101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block216 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩],243,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block215 (.nil))
      23 83 0x170c010f57010a4d01082d01682203072c291a4d060606010c0d0007430104df020300051601de0402000005000e2401030204c3040100000800080e01060a0103020080030206000302060b00280101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block217 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,2,false⟩],279,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 106 0x62b017439530195180f27180c130a00000e0005040103020700000000070005180104e9040104000a35010b1001ff04010300081d01050d01d50401000003cb0700060801ca01000f25010e19019d01000608019c04020004000d0601030203020605003e0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block218 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,2,false⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block217 (.nil))
      25 171 0x3026b2a2a3612231f3408350a0d0009730112cf020005080112ce0200061f010106008104000650010bcd040100000ad508000508010ad402000a6c01080e01099d0200070e01052101089702000839013001ab375305010c1609120b1212010e1000080e01070101060a01070100050a01050801e10401030006110106a10200060801a004020000050010060103020302060001050081058902000003020588040215002f0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block219 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩],191,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block216 (.nil))
      25 151 0x151601175f010fc702000523010fc604020400087e010ef10407b9050005260107b8040300000aa70800060f01a60402000000000a8502000003020a84040583020100030205820404001d000f1601100c0106080100800302060003020600740b150e060c17101548181206190e19000c0e010b2401030207830404111d341c271e0a040d0a050100030203c104031900230101000100
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block220 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,3,false⟩,⟨97,1,true⟩],339,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 108 0x1822010106008104ab06000f24010f18010700000003f302010009000c0601082b01d1020c5101a964100b251c04010a0503cf020d46018041174d0d12252004010c05042200081c0103c30236200b24018d530c1024010a0503c10203000003020302061b003e0101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block221 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,3,false⟩,⟨97,1,true⟩],265,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block220 (.nil))
      26 163 0x50601093a010d031c01e8603008110554120b01010e100007019d010105008104000a018c0108c1020005080108c002000e1f01086b0107ed020005080107ec02000a330103020200062b0101c317018f2f601b15231b44080204010e110007370105ef0200061301ee01000613010302060005990207000523019804020000030202f8172330040b2e0f064538010c15000b110103020581040106002b0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block222 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩],295,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 161 0x3020200083f01092e2c0184101404543018300c04090e10000776013a6f2601060e220c0c2709190c0d00090101051901b9040103000a26010106008104870600050d0104860200050d01f90100066501f80402000400050e010e3a010a2c0132030c200c05312e1e1215040c0d00050801070000000400050801c104010004000906010d080102008003020600039d0200000302039c040212003d0101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block223 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩],231,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block222 (.nil))
      24 95 0x1b29010009db030005080109da0402000500180c010f41010a3701082d0101a552681b261003090c5e0e0d0c0000000012000a1e01e90100081e0106040106000302070500071601030205c104010000030200800302060f002a0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block224 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,2,false⟩],295,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 111 0x3020200062a010c02ff0b12362428320d4d120c04030e10000701800104df0200061301de01000a420104a5020300050a01a40402000000000302049504010d001b2501d90100060801d8040200040012060107130103af0200060801ae0402000003020302060a00400101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block225 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,2,false⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block224 (.nil))
      28 111 0x30264266f0507140c0a462440010c0f0007010106260115a902001526010f5b010b950401000500180601092f010301ca41080b1e020205019518120c070e1100092f0106a9020005080106a804020400081401030200000000030205f90401000003020302061300340101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block226 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨97,1,false⟩],203,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      41 100 0x8330168af040104000c4f010ce302000508010ce20402000006000610010bad04010400072c01050f0107cf04010400050701c30100060d01c204020000069f0700050801069e0402000006000802010302020044010106080103020200050101000100
      (by decide) ⟨101, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block227 : (⟨[⟨3,2,true⟩,⟨5,8,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩],309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 85 0x80f0101060081000500107001048b02335401a3262519290108010a0502000003020716000601010644010e20010b1201c502010004000906010b0801090e01039f02010000030200800302060d003c0101000100
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block228 : (⟨[⟨3,2,true⟩,⟨5,8,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨97,1,true⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block227 (.nil))
      29 112 0x601a001030211810405000d018a010b08010d740109ed020196570e1b20100a220420070a0c0509eb02030017001008010b4001063a01030206030009370105f102285e5a030914110b1c26020808010e050214000a0e0105c702010000030200800302060003021000370101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block229 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block219 (.cons rankSevenRaisedFivePackedV2component_10Block218 (.cons rankSevenRaisedFivePackedV2component_10Block221 (.nil))))
      23 119 0x30203020302050700050101060801d9010006018701a0d8040204000a640173970439e1020100030239cb04030e000d26010f1a0106340114b904010000030208000c4b010f49010f3d01030202000c2c010184c103000509010184c004020006000504010606010302060003020607000e0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block230 : (⟨[⟨3,2,true⟩,⟨5,4,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block229 (.cons rankSevenRaisedFivePackedV2component_10Block226 (.cons rankSevenRaisedFivePackedV2component_10Block223 (.cons rankSevenRaisedFivePackedV2component_10Block225 (.cons rankSevenRaisedFivePackedV2component_10Block228 (.nil))))))
      15 135 0x52401820302109f039400820900082001269102030005640111830394008206000d2d01050c01030100061701055c01000026850400051b01268404020400105d0145b9020000030245b804020b000601010a0e0123f10200060e0106320110c90401000003020080030206000e00060601030206000302060700140101050401030202000400
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block231 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block201 (.cons rankSevenRaisedFivePackedV2component_10Block180 (.cons rankSevenRaisedFivePackedV2component_10Block179 (.cons rankSevenRaisedFivePackedV2component_10Block208 (.cons rankSevenRaisedFivePackedV2component_10Block203 (.cons rankSevenRaisedFivePackedV2component_10Block202 (.nil)))))))
      22 141 0x202020205001f062a24776c3b121e018436010c0000000018000508010202070003020700010600810c00070101073d0102d904010400095b01050401020100055701068a02c60082020201fa019700820e00052301050f010615010518010202008003020600020203020600030202020613000c01010b1a01030202030009040103020503000a0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block232 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨89,2,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 183 0x202008004001050010e5a010c320101f5021e1203051a033705080501f1025617011e481c1804080604030c0501ef020500000202020200802a00050e01091801060401060003020202060008000608010080020206000202060001bd02010000151701056c070a130e010a0b24010e000000020207001422042c02176f6e392e02020c33000b310101b30201000011671c345c1b0a3e351c09010c00000000170005040103020700000001ad02010a00270101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block233 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨89,2,true⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 251 0x20202a9040108000601d101029b026401c62c140e0e12101d1a0a05029902130f136364110a362e10180c0c070e050424000701be0105100103020603000701b001083a014b565b07014e16018b01930b2d091a01010f0000003843481a3108730f0301aa022d0c23000901940101df02010005000504010202060001d9021f0c2f3d010a2108411d08020c0502000001cf020100000000263314016d5c09085c0744300c2d0006010105040103020700000001c50213050b221e062834040b01010c0501c1020300000106008101c1027828018d031320114c0f010a050232000a0e0101b902010005000504010302060300240101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block234 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨89,2,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block233 (.nil))
      14 149 0x302000000000699080006080198040200000500085d013f43028e0c063212040f15091b01480f000a5f0105af020300051801075f010700010600810600084101020205850401000004a50a00053a0104a40200073a0107360102020600020500052c015513064701b03b181830060c0402010e1000091d0103af020000020203ae0402000c0005040103020603000e0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block235 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨89,2,true⟩],375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 128 0xa2b010d2301cf0100062301ce01000b23010f2d0104a1020300051201a001000b3501055f01048d0200065f010b080109150103ef020300053c01ee040203000a3c011b02486d1107052a0615090d06120e0000001a1d0f5d1e2a07210304010a0e010e21000b1a01030203e704010000030200800302060f003e0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block236 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨89,2,true⟩],279,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block235 (.nil))
      30 119 0x30200800400076701000bb703000508010bb6040204000c2401141a0107d302000e2401070000000400070a01c50401030006400106a104010005000b0e0106080100800302060500072a010b290a12084024530d0c2424120c04031011000b18010302059f0401000003020302060d00360101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block237 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨89,2,true⟩],237,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 19 0x1e0201030208df04ba00820800370101000100
      (by decide) ⟨118, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block238 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨89,2,true⟩],319,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 114 0x50d01e70401000008a7070005080108a60200084f0114240108490106cd02000649010e2b010c230105d1020300052001d004020300062001060601030206030009120100000302058d04010000030200800302060004f31400060801f204020000030204e503ff00820d00410101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block239 : (⟨[⟨3,2,true⟩,⟨5,6,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨89,2,true⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block238 (.nil))
      25 108 0x302048a02ed00820800057c01820302668b04810082090008019701030238d104f1008208000708010b3001062a0108120119ff02000b1201055b0114dd040104000a1f01030202000815010af902000508010af804020000030200800302060d002c010100030202000500
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block240 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨89,2,true⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block234 (.cons rankSevenRaisedFivePackedV2component_10Block232 (.nil)))
      18 164 0x2020200060a010997040100000600051101ab04010300062201089702000511010896040200000106008105810c0005110105800200087c0104d9020005080104d804030005630102020080020206000202060b000a0c010636010504010202070015235f141415311214010a0f000512011173681b234609190e0504010c0000000011000504010302070004000e190103bb020000020203ba04020b000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block241 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨89,4,true⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 107 0x302030300051e0104d9020006280105df01b1008206000747010531010e600103bb0201000500050e010e19010302060300061e01020203020600030202020600020200800202060001bd16000619010202070300050901050d010106008101ad02010800330101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block242 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block231 (.cons rankSevenRaisedFivePackedV2component_10Block230 (.cons rankSevenRaisedFivePackedV2component_10Block214 (.cons rankSevenRaisedFivePackedV2component_10Block209 (.cons rankSevenRaisedFivePackedV2component_10Block210 (.nil))))))
      17 121 0x20202d9020500054a01d804020000050008580107095c0c1f0c19120a0706020f040102100000005a152824031248021f040a1f000701010b34010c3601b904010300082a01070c0180010006040106000200052b0105040103020703000b1101020202af0401060007010105080103020200000000000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block243 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨83,2,true⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 129 0x2020200120196010e7c010504010f7a011c28190b34141d01091a4f010c0d00081601df0201000026161b0113726602080e0007560101d30201000001c902040110030a3a19300a0a03020c0501c70204211803151818102c0d0a0501c50205002b00110c01030206000305000508010080020206000202060900240101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block244 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨83,2,true⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 200 0x2020302060500077d0109230191022e151e360415091238301c17630c06011005028f02031800057001066c01890100052301028802000523010500810302070600050101050d01f70401000001eb020000020201ea040200000106008101e50220110b2501c50d0834332712010c0501e302032c000b0e01db020103000a400101d102010005000504010202060001cd0206072064180306030d2322030c0502000001c30252012b36122e01363243270501010e0502002d000504010302060300260101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block245 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨83,2,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block244 (.nil))
      16 199 0x202000011d9060005080111d8040200000600085201030100050d010ca5040100000b8108000527010b80040204000a4c010adb0401040005790102010008350107e7020005680107e6040300067f01072f0102020600020206001b01ce0194018c0f29020806010a16000b660102020599040106000a4c012a762a6d0314283202151f0202010e0f00060c0102070200093401038902000508010388040200000202000002ef021510442d20523c0602019b0a0502001c000504010302060300160101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block246 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨83,4,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 77 0x30202000923010929010d15010000000004000f37010302060003020207000a3301080c01df0201030008280101d302010000000008000d080103020600020200800202060b00340101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block247 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨83,2,true⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block245 (.cons rankSevenRaisedFivePackedV2component_10Block243 (.nil)))
      22 175 0x3010005450106250143d902000825013a8502000541013a84041d8702010002021d8204040e00060e010ac7040104000a019201099f0401040005018a010200800300083e010106008105e70600060f01e604020005410105b7020005080105b60402000500111e0106120105040106100180020200800302060003020600020200000012000504010302070033031f680b0702051f09461b15070e1300111701020202b3040106001d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block248 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨83,2,true⟩],463,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 150 0x25018d430524090f241e0c2a2d09130e000000661d53216016150527250a1e00080101051a0106ab04010400126d01053501eb04010300077801067201184701061e01a50100060d01a40402000005890700061101880402000400053c010581020005080105800402000500110801030200800302060004e30a0005080104e2040200000302030206000106008110003d0101000100
      (by decide) ⟨231, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block249 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨83,2,true⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block248 (.nil))
      34 111 0x3020200050601167501093d0108f9020005080108f802000b6d010f42016c13470149124737250f0e0303010e0f0006080100000200061201d7040103000c35010302079b0401000003020a000b080109150106bf020005080106be04020000030200800302060d00400101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block250 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨83,2,true⟩],351,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 87 0x1039010506011758010de502000508010de402000b23010f2d010b8102000508010b8004020005000d20010a8902000620010c080103020080030206000800050801db04010000030208c3058800820d00430101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block251 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨83,2,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block249 (.nil))
      23 85 0x30208f504cd008208000c0201030229bd05ea00820800187b010a1601066b01278304010400131f010012a7030005080112a604020005000b0e0106080100800302060003020302060b0028010100030205000500
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block252 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block242 (.cons rankSevenRaisedFivePackedV2component_10Block240 (.cons rankSevenRaisedFivePackedV2component_10Block239 (.cons rankSevenRaisedFivePackedV2component_10Block237 (.cons rankSevenRaisedFivePackedV2component_10Block236 (.cons rankSevenRaisedFivePackedV2component_10Block241 (.nil)))))))
      25 89 0x30208d403da00820800077e010520010c3c016ec70437a7020100030237a30403000f000d08010714018001000c060103020600030206000628010ced04010400210101050401030202030005040102020500000000000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block253 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨79,4,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 82 0x8450109c3020104000623010929010d150100000003001033010302060003020207000b2f0102830201000003020202060b000509010701000501010d080103020600020200800202060b003b0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block254 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block252 (.cons rankSevenRaisedFivePackedV2component_10Block247 (.cons rankSevenRaisedFivePackedV2component_10Block246 (.cons rankSevenRaisedFivePackedV2component_10Block251 (.cons rankSevenRaisedFivePackedV2component_10Block250 (.nil))))))
      18 123 0x30203d20388008203025b91058a00820302021300062f018203022fa506ca00820900061b01419f0200050801419e04020000030200800302060003020302061300120101083301072f0105140102020ec501c00082020200800202060f0008010105140103020503000508010302020003020500000000000c00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block255 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨73,4,true⟩],107,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 81 0xd72010b640100000003000c2b01074f010b270102e30201000500053001af02010300091f01081701050f0102020600010600810800080b01061101020200800302060003020202060d003e0101000100
      (by decide) ⟨53, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block256 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨71,2,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 172 0x39b0200051901039a040200050005018d0107010007520102f50200060d01f40100050d01d70100065b01d601000f5b010c3601052a01084d01242a01350c03090a44130a000000020f000557010519019b040103000e190102830200050801028204030005390100800200060401060003020202060002020600592d093f0407042430360210510a0e000000001f0005040103020700000001e9020000020201e804021100290101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block257 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨71,2,true⟩],181,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 140 0x20100052401076901e30100056901c502010300093601077b010700000002bd0600063a01bc0402000002b50229161f122a2c0c060332016d0c0502b30203001b000704010600030300072b010600010600810297020900050a01960402000538010202028304010007000a0c0105060103020600020202020609000d150106020103020200250101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block258 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨71,2,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block257 (.nil))
      16 178 0x60e01070001060081000000000a00054201f9040100003a1d3402284416120e0567370c12000623010207002440030d1229411201c511020f000a54010a2801c5020000020203c40402000003026907074137018f0c06481414560e050e1e000a2401af01000c240108190d3461136301766101010c0d00093b01038b02010005000604010206000301d5092d120350300607161f01130e130007140102ef02010005000504010202060300140101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block259 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨71,2,true⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block258 (.nil))
      17 130 0x30210e1020500050e01e0040203000a4f01108b04010005000557010bdd02000559010bdc0402000500060e01051001060401060003020400082a01131d57480d5071040648433a01130e0f00050101092701f304010004000704010600020300050f0104d3020300050c01d204020300060c01020204c304010600170101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block260 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block254 (.cons rankSevenRaisedFivePackedV2component_10Block253 (.cons rankSevenRaisedFivePackedV2component_10Block255 (.nil))))
      14 149 0x30207e505fc0082020208f701e4008210000e5f0112bb0eab008206000b6501074301098e01e500820600157101072501098b058c0400050b01020215f001cc008208000901010522010202050300051e0127b308f300820302020900061d0182010009220105180102020cc801cc008200090007200106060103020400030202000302040b000504010202050300060101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block261 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨67,4,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 81 0x50a0102010008720103e50200091e010f4d01053d01f702010004000a3701cd01000e1b01072b0101060081028f0201000900090e01030202030007080103020600020200800202060b00340101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block262 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block260 (.cons rankSevenRaisedFivePackedV2component_10Block259 (.cons rankSevenRaisedFivePackedV2component_10Block256 (.nil))))
      21 169 0x202030205050009120129ac0fbf00820302020900060197018203020898bc0fa700820a000a019e010302020300054e010c3e017a20031e4e211001800b011b010c0e00057301070000000400050f01f104010000000006c5090005080106c4040200000202020200800c00050e01091c0103020600030500070e01030202000810010604010080020206000202060900160101051001030202030005040103020500000000000800
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block263 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨61,1,true⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 107 0x393020005080103920402000500151e010770010b1001103601084401050801e30401000002020700121e010c1001093501050a010080020300050c010608010302020005040102060002ab0500060801aa040200000202020200800302060003020612002e0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block264 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨61,1,true⟩],167,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block263 (.nil))
      20 171 0xf100110018f01097f0108018d012f062c0d0f0f0306181206010c0000000011000c360106010107690105b10402db0500063501d80403000002020700093701064501050401030207030005390104af020005430104ae040299050005430102970404000500051001060c010600030300050a010080030202020600020206000000000f0005040102020700000003c1020000020203c00401e3020100020201e004041b001d0101000100
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block265 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨61,2,false⟩],231,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 149 0x3a102000734010630018f021e2444110b240c1f074606010c0502000013000c480103870200054801f301000e1c010812010106008102db06000c2c01020100060a01051e0102020600020206000800053701c30401000002bf0201000a00050401030206006a3c030c0b4e233f251802020c00000000150005040103020700000002bd020000020202bc04021100270101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block266 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨61,2,false⟩],183,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block265 (.nil))
      16 173 0x103030170b3e6306451602010c0000000302000000001600053b01b30402000a019e010d64010f241501081b4503014a0c1311010e0f000b018c01058f0200050d01058e0402000004ef0800053f0104ee04020400165601572c6420090f2807410c06070c0d0006010105040102020700000003fd0800060d01fc0402000003c3020000020203c2040200000106008103b70201001b0007040106000302020206000202060b001a0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block267 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨61,2,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block266 (.nil))
      15 211 0x302000019b7060005590119b604020400070e01e1040103000a300116bd04010400055501091e010eb1040100002e05311f0f050b361f0c04010c1300060101067901093f010dbb0200057d010dba040200007b2b060412054014522907010c00000003020000030207001a2806210660180c0c30102010150b01102f000c01010528010ba702000c1601010600810000020208d70401000d00050401030206000000020207910401000d000504010202060006e10600060f01e00100060f0106cb020000020206ca04020b00170101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block268 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,3,false⟩,⟨61,1,true⟩],235,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 226 0x3eb020c1b67044f033a29140e020804010e0503e70203001800050401055e01830c1401822c601a281e010a0c000501c20102020700000003df0800052c01bf02082563133e063630070f0d0e0c050211000c18010302060300060a019d0100076301063f010506010302020206000106008102fd020e0935362a10065608010a0502fb0203000002f7026425041e0c063011090e082e01020e3100093a01f302071811010a3e23140408401f01010e0502000002e502011900071a010202cd021232380e3b600c130b0401020c050200000302060002c902011d00310101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block269 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨61,1,true⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block268 (.nil))
      14 208 0x1000f7901053e1c1d1b1904236709000549011e05010522112f1c04322a050c00084f011c372201b21721021404190a00000e00135a010591040100001320164b012c1f3c11070a110005018d01070000000120080f6030031a1a5603010c11000601010504010202070044300532292a061c0c08074c010606011015000501010c5701020204b30401000004a7023336281127240f1b150d440606010e0504a302031f00051801071401020206000202060004870201000d000504010302060300090b01030202000b0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block270 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨61,1,true⟩],181,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block269 (.nil))
      16 200 0x30200000b810600050d010b80040200000aeb0800061101ea04020300061b010ac7020005019d010ac604020400070c01fb01000b3c01e701000c01990163121d4e2e520a61090111010c0d000d4c01090c01b30401030005010105040102020700043a221c04170d09080906180603120006140101365502011716052a0204662d040e000000120006230103020703000f3f01079d0200000202079c040200000302071000072001020206dd040100070007040106000302020206000202060b000e0101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block271 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,3,false⟩,⟨61,2,false⟩],227,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 148 0x90c010f2d0104a502303f21271f1a052b7c150a0504a302030014000c06010a4501073f01060003a7020b2257020a26151a1658340301010e0503a517000a1a01039b021425019b0229432e310805039910000b2501020100071d01e902500c0410650a02246c240c010c0502e70203000002020302060002d3024c1e27212b2c04351b0f250a01020e05023000410101000100
      (by decide) ⟨113, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block272 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨61,2,false⟩],181,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block271 (.nil))
      18 172 0x30202020000118d0800051301118c02000a3d0110b50200050f0110b40200060f010acf0200051b010ace040204000c3b010104008109e5020700051001e404020005580108440109c70401040006610106340108db0401000500070401060003020400060401060100053f01070002020700010600810a000c38010202069b04010000030200000302070f00091d0105970200050801059604020000020203020302050d001a0101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block273 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨61,1,true⟩],161,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block270 (.nil))
      14 212 0x20202000801c90150f3040104000601bb0144b1020300050c01b0040203000854014489040104000641013aa902000552013aa8041d9502010002021d9404040000030201830e1b083c1e3e1c1e0c060d1f00061401156a0f0b01ac08061f018f0402010c0f0009010106580122d90401000000001ffd0a000517011ffc020007260107220112810200050f011280040300052801119f0200051501119e0402000500050401030206000cb7020700050e01b60402000003020000000002020c8704010012000504010202060300100101000100
      (by decide) ⟨80, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block274 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block264 (.cons rankSevenRaisedFivePackedV2component_10Block267 (.cons rankSevenRaisedFivePackedV2component_10Block273 (.cons rankSevenRaisedFivePackedV2component_10Block272 (.nil)))))
      15 234 0x200061101290100061501290100051501030100052f01060014af040005080114ae0402000006000766011201010550010302030200000194d10900051c010194d004020500062901558d04010400061b0151a3020005390151a20428d9050005390128d104040400087f01060401008002020600020206090005230118d30200062301150100063a0115d6040af705000523010aeb040404000632010dd50401000000000ce30a000517010ce20406b5050005230106b10404000009d7020900050c01d6040203000616010202099f0404d1020100020204cf0403100017010100030202000500
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block275 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨59,2,true⟩],243,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 107 0x170c010e5901060a0105320102010005490106005c10142406060c1a281817020c0f000901010519018b040103000a190105150181010005080103800402000006000d0e010201000c190102d5020005080102d404020000020200800302060003020611002e0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block276 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨59,2,true⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block275 (.nil))
      22 137 0x50c01ab04010300085301088d02001253010b6b010504010202070300051f0105c9020005690105c804020000792b3c1634071201011112010c13000b5a01020204db0401000700091601061201050401070c0103020600030500050801008002020600020206000000000d0005040103020700000003f7020000020203f604021100210101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block277 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,3,false⟩,⟨59,2,true⟩],269,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 159 0xc0191010301000501a60104ad02000a0c010495020104000a6701061f0103c5020e0a260c032b2f31220e240804010e0503c115000a400110042001b944145503010f01932d09130e1100074d0101060081000003a302010000039b0237500184022b41091b0b020a0503990203000002020325000f06010202020206003a460101b12b1f5b6517020a00000002020700000002f502011f003b0101000100
      (by decide) ⟨134, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block278 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,true⟩,⟨59,2,true⟩],227,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      42 22 0x9020113140102010011020103020200510101000100
      (by decide) ⟨113, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block279 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,false⟩,⟨59,2,true⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block278 (.cons rankSevenRaisedFivePackedV2component_10Block277 (.nil)))
      24 124 0x17c3020005210117c204020005000704010600030300054d010649010bcd020300050e01cc0402000005000848010ba304010000030208b70a00061101b6040200072d0108a1020005080108a004020005000a0c010b22010202060003020600061f010202069904010007000d0601020203020605002e0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block280 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨59,4,true⟩],227,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 72 0x50e01063b010f1f010625010000000004001008010a2b010506010302020300093701038d02000f2301090a01020100080e0102d502010000020200800302060d003c0101000100
      (by decide) ⟨113, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block281 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨59,4,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block280 (.nil))
      27 82 0x55701820000020225f502f0008205c2d70e0005090105c2d604020500092801082001051801061e01080e010893020100000202008003020600030202020600020216003b01010003020200020205000900
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block282 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block274 (.cons rankSevenRaisedFivePackedV2component_10Block262 (.cons rankSevenRaisedFivePackedV2component_10Block261 (.nil))))
      26 107 0x52f0182020200000500051401030100050c01030100050e0102020600020200800202060003020e000639010a0e0104f902010400220101073201030202030007240102022ac3028b00820800060e0103020400030202000302040b000504010202050300060101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block283 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨53,2,true⟩],401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 128 0x92401050a010c3901051901a901001067010497020005670104960402000003020800130c01053801020206000202060053032b0b5b08092805093b480412090110000000001d000504010302070300050101051901f5040103000a1901051501ef010005080103ee04020000020200800302060003020611002c0101000100
      (by decide) ⟨200, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block284 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨53,2,true⟩],339,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block283 (.nil))
      24 99 0x916011a3401081401055c0105ad0401000500080a01051201050401070c0103020600030500050801008002020600020206000d1211441413121b0506213912010e000000030e08083309122046070a27000b1101020204d904010600290101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block285 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨53,2,true⟩],283,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block284 (.nil))
      21 177 0x2020c990401000000000bfd0e000508010bfc040200000600090e01053b0102020080030206000302060b000845010649010b3d0107f3020300052401f2040200056d01008002020600020206001115410a2412480a041303010c17000514010701000f3a01053d01db04010000074f073e0f06260430060c010c120005140161782a0d08061b24144204180c010e0f00050801030207030007120106b7020000020206b604020b001d0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block286 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,true⟩,⟨53,2,true⟩],411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      46 13 0x30020103020200590101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block287 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,3,false⟩,⟨53,2,true⟩],439,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      40 144 0x906010529010202060004000513019704010300081301068702000508010686040300050a0103020600020500061401cb040100000302020800053601030100050d0105890401000004f1020000020204f00402000004e9021808251818077d093e3021050c0504e50203000003020302020204cd02290c781b212c04303f011c050c0504cb020345004d0101000100
      (by decide) ⟨219, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block288 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,3,false⟩,⟨53,2,true⟩],333,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block287 (.nil))
      33 112 0x65142330c213d07040d0a0b00060101057501108504010400054a011525010add02000508010adc0200062501020100080c01071901061b0108af020005080108ae02000a1b0105010102060007a1050005080107a0040200000202030206000000020206eb04011400410101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block289 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,2,true⟩,⟨53,2,true⟩],289,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block286 (.nil))
      37 20 0x3020203001f0201030202020400470101000100
      (by decide) ⟨144, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block290 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨53,2,true⟩],239,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block285 (.nil))
      18 98 0x100064701055a01020201c689046391020100020263840403001200180c010d3c01020100060a01052e0102020600020206000def0a00060f01ee0402000000000dc709000508010dc604020000020200800302060003020611001e0101000100
      (by decide) ⟨119, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block291 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨53,4,true⟩],253,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 98 0x508010e6201094e010ddb02000c0e010c8d02010005000b3a0108220107f902000814010202060006e10201000006bb0201000f00090e01030202030005080100800302060002020202060005b1020100000202059b03de00821a00430101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block292 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block282 (.cons rankSevenRaisedFivePackedV2component_10Block281 (.cons rankSevenRaisedFivePackedV2component_10Block276 (.cons rankSevenRaisedFivePackedV2component_10Block279 (.nil)))))
      20 169 0x2db904000517012db8040200050005040106590121b3020005110121b204020400061b011eef02000524011eee040fbb05000526010fb7040404000f7c01ead30200054a0103ead20401f5ed020100020201f5a9040411000d3d010c31010525010202060002050005250102020d990401000000000cc70c000508010cc60402000002020080030206000302061100140101051001030202030005040102020500000000000800
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block293 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],8431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 161 0x601840144d70200061f01d601000b1f01064d01c30401000044bd020800054001bc010009018401075001020206000f1a131d04140418180201030f070e000000080a20300c18170310010a2100070101060a014483040100000600052301fd040103000f3a01092c0143d90200061701d80100061701030206000106008143c70a0005080143c6040200000202008003020600030202020613003e0101000100
      (by decide) ⟨4215, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block294 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],8271,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block293 (.nil))
      34 144 0x50e011001a001061f01ff01000c7a0145eb0200061d01ea04020300075b01e3040100040007630145bb020300054801ba04020004000608010b5c010e0f15061e0c060c0908010c0c0e0a0f000514010711072d020110070b0e0c11010c06011011000b36010202459f0401000700061401090601030202030007080103020600020200800202060b00400101000100
      (by decide) ⟨4135, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block295 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],8103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block294 (.nil))
      36 111 0xf0801116a01479f020300050a019e0402000400051801479702000c2e010301000a1601f904010300084801020100054201051501d504010004000a1d01c70100061d01c60402000400090801020200800302060046a3020000020246a20402000003020202061a00440101000100
      (by decide) ⟨4051, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block296 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],7935,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block295 (.nil))
      33 149 0x5018a010b7a010106008149b5020700050a01b40402030006290149a30401000048fb020900051201fa0402000400084a01060a01e104010300072801d904010000020600052801181e38011e02040a0206060c12070e0000000302071500054401020248a904010007000b1e010916010b0e01030202020600020200800302060047eb020000020247ea040219003f0101000100
      (by decide) ⟨3967, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block297 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],7789,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block296 (.nil))
      37 135 0x2020203000e5b010f10010835010c43014aad020300050a01ac04020300066e014aa30401000500090e010302020300070801080e01060601030206000202008002020600010600811000053401d504010000091b0c05011d0112060609021f06060d100000000f09063c0511014f04080c010c26000b1101020249cd04010600410101000100
      (by decide) ⟨3894, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block298 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],7623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block297 (.nil))
      35 134 0x301000a1601070e01020100080189010934010f0318110f1e22050709090606070e0f0005080107000200070a01cb0401000400062401c10100082401070c010541010302060003020207000712014c87040104000a2301051101eb04010000010600814bd90b000508014bd804020000020200800302060002020202061300440101000100
      (by decide) ⟨3811, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block299 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],7499,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block298 (.nil))
      36 113 0x115101f5040103001a5e014ec10200063901c004020004000e4101065d010b3301010600810400050d0195040100004e8107000508014e8004020400092c01082401051c010202060300060a01e104010000000002024dcd04010000020200800302060003020202061c00440101000100
      (by decide) ⟨3749, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block300 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],7311,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block299 (.nil))
      32 139 0x906120333140102101e08040c0c0c011000001300062a01061201db01000c5101051b01c3040103000c6a0107000000519f0600054f01519e04020400081001051401cb0401000400072c010106008100000202509d0401000d000e08011123014fad02000508014fac0402000500050801020206000202008003020600030202020611003e0101000100
      (by decide) ⟨3655, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block301 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],7131,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block300 (.nil))
      36 106 0x2020200071a010b140103020603000c6d010b420153c1020300051801c0040200000302020800072701064a010202538b0401000052ff0a00062501fe0402000400100801091501528d0200050801528c04020000020200800302060003020202061300440101000100
      (by decide) ⟨3565, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block302 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],6973,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block301 (.nil))
      37 99 0x102701050d01cf0401000057c1070005080157c004020005000608010c510105130156f5020300051801f40402000003020700093001053e01020256a90401000003020a001808010201000b0801020200800302060003020202060d00460101000100
      (by decide) ⟨3486, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block303 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],6829,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block302 (.nil))
      35 122 0x3020203000c2501e90100062501e80100134401091f015a930200051f015a92040200000600051501f101000855010202060059af060005080159ae0402000500100801093001030100050601020202020605000612019d01000612010701000716010202588d04010000020200800302060f00400101000100
      (by decide) ⟨3414, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block304 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],6681,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block303 (.nil))
      31 153 0x82b015eb5020300051001b4010006410103020603000557015e8d0401000500060e01062b010e51010b49015cd1020300052601d00100085f01020206001324121707042c0a02250a000000030207150005320102025c99040106000a390103020202060500092b01062e040d090a081a0a0c060609040e0f00071b015b9d02000508015b9c04020000020200800302060d003a0101000100
      (by decide) ⟨3340, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block305 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],6531,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block304 (.nil))
      33 157 0x62a90200061501a801000c15016293020005080162920200135d0107790161d1020300050a01d004020300066c0161bb0401040012300160d1020005130160d004020400084f015fe9020300051a01e8040200040005080103020600020200800202060b000522015f9704010000071303030b220f350b020c0c06070e0000000302071b0005120102025eef0401000003020202060d003e0101000100
      (by decide) ⟨3265, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block306 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],6361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block305 (.nil))
      32 238 0x301000b1c0168950434910500053f01340100050182010202070000000600072301fb04111504020914040801030d021005100110051400051401fd0403030006430167e10433fd0500064301f004030300077d0109540166fb02141a02041004140a0a050a050031fd020266f9041700051401bd0404000400055c0166950433930500051701338a0403000065fd0800062301fc0433810400062301fe04040300063b010202060001060081659b0200000202659a0432d1020100020232cd040400000302022200081a01052001020264a304010007000b080100800302060002020202060b003c0101000100
      (by decide) ⟨3180, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block307 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],6259,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block306 (.nil))
      30 159 0xe01c501030207030009019b016bb30435e30500062a01d9040300000302020800122c010571016aa50435930500057101359204030005000d08010967010b5f010d1e02033b1a2a0301210a0b000729016981020031c1020268ff040b00052a01c004030000181806103214081f0d0c0c010c12000b2a01020268e50434b5020100020234b204030000020203020600020200800202061f00380101000100
      (by decide) ⟨3129, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block308 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],6103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block307 (.nil))
      34 209 0x85101010600810000020271bf0438f30d00064d010701aa0103020600360308040b2e05071a1c0c0606010e13000701be0170fd02002ff5020270fb040b00051c01be0100093101077f0170990438930500057f01388c040300006fd90200309302026fd7100005330137ec0200096a01080e010840010954016ddd020030c302026ddb0a00061501ee040300006dbf020030c902026dbd041000052201df0100082201020206000302020700051c0102026ca70436a30201000202369304030000020200800302061900400101000100
      (by decide) ⟨3051, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block309 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],5941,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block308 (.nil))
      33 230 0x79d30218300c0417090809080579d102002ec1020279d017000539013ce9040504000939010a310108063c2602022a0c010a0a000901cf0176ed02002ef7020276eb0a000539013bb60200103901083f0175af043add020600051501d704030000758b02002f9b0202758904010002023ac516000b7101086901061a0105320173d50439f3020600054701ea0403000003020202060a00054101020206001e0c1b1419270f0c0c04060206070e1300050801070100052b01020272eb041c0906021810040507080801020e0e050100020239b5040300000202008003020626003e0101000100
      (by decide) ⟨2970, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block310 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],5829,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block309 (.nil))
      29 172 0x50194010d7e01060184010701000a5201b9043fe10400065201dc040300001b013002110f08052704061000052601180515090c0314100903060606070e0f000714012d10062a04220a160e0a02010c0d000d730102027f8b043fd302010002023fc50403001100050801092201060e010b3701030202020605000b2301030206007ba302002ea302027ba104010002023dd104030000020203020600020200800202062600360101000100
      (by decide) ⟨2914, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block311 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],5691,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block310 (.nil))
      34 193 0x90198010701a8010189c502002cc502020189c30c0005270144e20403000500080181010b1f01f702002ce902020186f40a00061f01bb04030004000a2b0186c102002cef02020186be0b00052b0143a00403000003020800063d010201000b270101839f02002d9f020201839d0c00054c0141cf04030005000d08010302060002020080020206000302070f00072f0102020181a70440df020900051701d3040300000180f702002dc302020180f5040100020240bb04031a003f0101000100
      (by decide) ⟨2845, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block312 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],5575,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block311 (.nil))
      26 215 0x201000801ce0193a902002bcd02020193a70b0005410149d40403040016019b010614065404080e07170a0a090c0d000a27018e9b02002c890202018e990b00052701478d0403000500056e01020100066a010666018ddd02002c8f0202018dda0b00063301ee040303000a330101060081018d9f020e02081808020204060a100408050e05002c950202018d9d200005330146cf04040000020200800302060d00072b010201000525010302070300052101018af302002cb30202018af1040100020245b90403000003020202061c002e0101000100
      (by decide) ⟨2787, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block313 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],5503,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block312 (.nil))
      21 189 0xa01d6010801ce01020206000305000676010b4701f702002b9102020198f50a00064701bb04030000041a0a2d13030401180b01120807030110160005140123030b3d05121003210305010c010e000011000a520198ad02002b9702020198aa0b000552014c96040300050008580111230102020195bf044af3020900052701df04030004000504010202070300092d010194f902002bbb02020194f704010002024abc04030000030202020600020200800302062400240101000100
      (by decide) ⟨2751, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block314 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],5409,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block313 (.nil))
      25 185 0x10172b0a0e0105170d020a190c00000f00083301a4c902002aa5020201a4c70b0005330152a4040304000664010201000a0199010e2501a2bd02002ab7020201a2ba0b00053101519e040300050005390102020700000500073301e5020e2a020404040420040d0a05002abd020201a1e31600062701f204040004000b350107010005470101a18f02002ac3020201a18c040100020250c70403000002180015160103020203000b08010202008003020607002e0101000100
      (by decide) ⟨2704, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block315 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],5283,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block314 (.nil))
      32 139 0xd7a010a720107290101b095020029cb020201b0920c00052f01588a02000b2f01085f010a6101acef020029e3020201aced0b0005610156b704030005000b0e0110080103020600020200800202060005131a150122021802140e010c000000001d0005040102020703000b200101a5a502002a9f020201a5a2040100020252d204031500310101000100
      (by decide) ⟨2641, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block316 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],5121,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block315 (.nil))
      35 207 0xa01a901090e010b640102010008019f01085601c4a9020c080605050c1408201404010c0501c4a7020028cd020201c4a51d0005210162940405000002020209000654010001bf83020028eb020201beff0d000531015fc1040304000a31010302000001bdff022e0c0b0104140408080404010c050028f1020201bdfd1e000551015eff04040005001508010301000508010080020206000202070900052c0101b6a7021404030d1c040814081008010c0501b6a5020029a1020201b6a304010002025b93040527003d0101000100
      (by decide) ⟨2560, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block317 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],5003,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block316 (.nil))
      30 209 0x15019501ef9f02002793020201ef9b0b0005310177cf0200066201030100084101ebe7020e2013010804041010110a0501ebe50200279f020201ebe21b0005310175f30405000500064101083101050601093301ddd3020027d5020201ddce0b000533016ee904030005000d080103020600020200800202060b00061b01d7fb020027ed020201d7f80b00061b01fd0100091b01d6cd020027f3020201d6c90b00051b016ba60200061b01000001d5a1020027f9020201d59d04010002026ad00403000003020202061e00380101000100
      (by decide) ⟨2501, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block318 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],4879,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block317 (.nil))
      32 197 0x53a0108400194bb0208240310051408100b0005780194b5020026a702020294b40b00063c018a9d02000e7801067001030100070186010288eb02260a1c02021012021c010a050026c502020288e51800063c0184b50404000500060801083a01063201000282b1020804260a2008060a08010a050282af020026d702020282ab1d00053e010181980405000600150e010202008003020607000721010302000001f4d102002781020201f4cc04010002027aa804030000030202020620003e0101000100
      (by decide) ⟨2439, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block319 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],4725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block318 (.nil))
      32 168 0xd01c3011232010002d1c90400064001d1c8040025af020202d1bf0b00064001a8e4040404000960010b7b01067301020100084c01c6c1020300052001c6c0040025c1020202c6b80b00062001a3a004040005000528010000020202bfc9040025cd020202bfc110000623019fe404030005000929010302000002b5e3020025020202b5e10401000202019af1040300000302021e000b08010202008003020607003c0101000100
      (by decide) ⟨2362, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block320 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],4597,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block319 (.nil))
      31 219 0x51b0193fb02002502020493f90a0006240189fd040304000624010489f103000560010489f0040023fb02020489db0c000520010284f804040006000a6601edfb0400248d020203ede80b00064001f6fd0403040005260105400102010010620107720103c5f5020400052601c5f4040024ab020203c5e40b00062601e2fa04040000030202020600030200000000020203b7e3040024b7020203b7d42000064301dbf104030005000618010f08010201000e080180030206000202000002fda902002b020202fda7040100020201bed404031e00390101000100
      (by decide) ⟨2298, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block321 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],4453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block320 (.nil))
      32 188 0xf08010d230106d5a302002b020206d5a10b00052c0103aa020011019d0105f3a7020000020205f3a60400239b020205f2f91400065101f9d302000651010201000e16010a08010b5501020206000202000004daaf02102606040c04080612010a050011020204daad1f00062001ad9704040005000a2801cda3040023d7020204cd870b00062801a6d10403000002020080030206000302000000000202049eb9040023ef0202049ea20401000202028f9c04032c003d0101000100
      (by decide) ⟨2226, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block322 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩],4307,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block321 (.nil))
      32 198 0x36da8f020003020236da8c0f00052f011bad8703000e4a01065c01020100075e0116c6b5020011020216c6b20b00051b010ba39a030008630114998502000502021499830b000548010a8cc204030006000e0801081001070801020206030008680109200109faa9040022c7020209f9a90c00062001fd9402000d2001d4d3040022d9020208d3f20b00062001aaa904030000030200000000020208a6eb040022df020208a69204010002020493b504030000020200800302062d003c0101000100
      (by decide) ⟨2153, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block323 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block292 (.cons rankSevenRaisedFivePackedV2component_10Block290 (.cons rankSevenRaisedFivePackedV2component_10Block289 (.cons rankSevenRaisedFivePackedV2component_10Block288 (.cons rankSevenRaisedFivePackedV2component_10Block291 (.cons rankSevenRaisedFivePackedV2component_10Block322 (.nil)))))))
      29 160 0x86401000100072d01020212850bec0082020204c7d4098d00820000001400050e01020202000601a2010201000a019e01820000020225fa04c1008201eedb0e0005090101eeda0300063d01008003020605000e6101076501050801051b010301000919011e8302000508011e820402000002020202060002020e00060c0102021283040106001501010d1801030202030005040103020503000c0101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block324 (hcut02 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,false⟩],29,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,1,false⟩],29,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut02 (.cons hcut03 (.cons hcut04 (.cons rankSevenRaisedFivePackedV2component_10Block323 (.cons hcut05 (.cons rankSevenRaisedFivePackedV2component_10Block96 (.cons rankSevenRaisedFivePackedV2component_10Block88 (.cons rankSevenRaisedFivePackedV2component_10Block91 (.cons rankSevenRaisedFivePackedV2component_10Block95 (.nil))))))))))
      35 114 0x20300051c010400020300071a010902010506010202030203020600190101115a01000001d5e3020000020201d5e204333a0707041b060f041003020c05010002026af104040000020200800302060003020631000c01010508010302020003020407000e0101050401030203000400
      (by decide) ⟨14, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block325 : (⟨[⟨3,2,true⟩,⟨5,1,false⟩,⟨17,2,true⟩,⟨19,6,false⟩],21,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 25 0x5080100000003001c02010402020039010100040204000500
      (by decide) ⟨10, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block326 : (⟨[⟨3,2,true⟩,⟨5,1,false⟩,⟨17,4,true⟩,⟨19,6,false⟩],21,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 21 0x2001c02010402020039010100040204000500
      (by decide) ⟨10, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block327 : (⟨[⟨3,2,true⟩,⟨5,1,false⟩,⟨17,6,false⟩,⟨19,2,false⟩],21,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 38 0x60a010300000004001c020104020200390101050a0100000402020004020400040203000e00
      (by decide) ⟨10, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_10Block328 : (⟨[⟨3,2,true⟩,⟨5,1,false⟩,⟨17,4,false⟩,⟨19,2,false⟩],21,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block327 (.cons rankSevenRaisedFivePackedV2component_10Block326 (.nil)))
      33 33 0x2001c020104020200390101050a0100000402020004020400040203000e00
      (by decide) ⟨10, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block329 : (⟨[⟨3,2,true⟩,⟨5,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],21,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block328 (.cons rankSevenRaisedFivePackedV2component_10Block325 (.nil)))
      35 41 0x2001c020104020200390101050a01000004020205000508010402030004020400030203000c00
      (by decide) ⟨10, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_10Block330 (hcut01 : (⟨[⟨3,2,true⟩,⟨5,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,false⟩],29,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,true⟩,⟨5,1,false⟩,⟨17,1,false⟩],19,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_10Block329 (.cons hcut01 (.cons (rankSevenRaisedFivePackedV2component_10Block324 hcut02 hcut03 hcut04 hcut05) (.cons rankSevenRaisedFivePackedV2component_10Block5 (.cons rankSevenRaisedFivePackedV2component_10Block4 (.cons rankSevenRaisedFivePackedV2component_10Block2 (.nil)))))))
      23 36 0xc0201040202000b01010d1c010402030004020400030203000302040f000c0101000100
      (by decide) ⟨9, rfl⟩ (by decide +kernel)
end

theorem rankSevenRaisedFivePackedV2component_10_closed (hcut01 : (⟨[⟨3,2,true⟩,⟨5,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,false⟩],29,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,2,true⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,true⟩,⟨5,1,false⟩,⟨17,1,false⟩],19,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankSevenRaisedFivePackedV2component_10Block330 hcut01 hcut02 hcut03 hcut04 hcut05)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem proofOfStep : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  change (rawFangClosedBelow [(3,2,true),(5,1,false),(17,1,false),(23,1,false)] 25 3 (10^21) ∧
    rawFangClosedBelow [(3,2,true),(5,2,false),(17,4,false)] 29 4 (10^21) ∧
    rawFangClosedBelow [(3,2,true),(5,2,false),(17,2,true),(29,1,false)] 31 3 (10^21) ∧
    rawFangClosedBelow [(3,2,true),(5,2,false),(17,2,true),(31,1,false)] 33 3 (10^21) ∧
    rawFangClosedBelow [(3,2,true),(5,2,false),(17,2,true)] 43 4 (10^21)) → rawFangClosedBelow [(3,2,true),(5,1,false),(17,1,false)] 19 4 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04, hraw05⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  have hcut05 := box_closedBelow_iff_raw.mpr hraw05
  exact box_closedBelow_iff_raw.mp (rankSevenRaisedFivePackedV2component_10_closed hcut01 hcut02 hcut03 hcut04 hcut05)

end FangRankSevenLeaf873BBFA1DA3E57E2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 :=
  FangRankSevenLeaf873BBFA1DA3E57E2.proofOfStep
