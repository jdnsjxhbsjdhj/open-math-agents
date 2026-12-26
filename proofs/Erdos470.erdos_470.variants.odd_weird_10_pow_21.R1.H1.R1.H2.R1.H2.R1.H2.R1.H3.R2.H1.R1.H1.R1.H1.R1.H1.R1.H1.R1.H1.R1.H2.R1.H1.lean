import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
For valuation 5 with no factor five, partition by the next prime powers.
The excess is a multiple of the gcd of each prefix and its divisor sum.
Discard prefixes for which every such multiple below 147 is represented
by a subset of divisors. Bound the last two primes simultaneously.

Adapted Maurizio Parton’s coordinates and residue criterion with Codex
(building on #15985), and @eljot1994’s evaluator with Claude Code in
#357250. This partition and the two-prime checker use direct kernel checks.
-/

namespace OddWeirdTinyCase1Coordinates

open Finset

private abbrev Coordinates := List (ℕ × ℕ)

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

private def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

private def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

private def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

private def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

private def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

private def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

private def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

private def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

private def tailUpper : ℕ → ℕ → ℚ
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

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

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

private def PrimeCoordinates (xs : Coordinates) : Prop :=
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


end OddWeirdTinyCase1Coordinates

namespace OddWeirdTinyCase1Coordinates

open Finset

private def LastRepeated : Coordinates → Prop
  | [] => True
  | [x] => 2 ≤ x.2
  | _ :: y :: ys => LastRepeated (y :: ys)

private def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => p * p
  | p, r + 2 => p * tailMinimum (p + 2) (r + 1)

theorem tailMinimum_mono {p q : ℕ} (h : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r using Nat.twoStepInduction generalizing p q with
  | zero => simp [tailMinimum]
  | one => exact Nat.mul_le_mul h h
  | more r ih₁ ih₂ =>
    exact Nat.mul_le_mul h (ih₂ (by omega))

theorem tailMinimum_le_number {p : ℕ} {xs : Coordinates}
    (h : TailFits p xs) (rep : LastRepeated xs) : tailMinimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [tailMinimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,hq,hprime,hodd,he,ht⟩ := h
    cases xs with
    | nil =>
      have hx : p^2 ≤ q^e :=
        (Nat.pow_le_pow_left hpq 2).trans (Nat.pow_le_pow_right (by omega) rep)
      simpa [tailMinimum, number, pow_two] using hx
    | cons y ys =>
      have first : p ≤ q^e := hpq.trans (Nat.le_self_pow he.ne' q)
      have rest := (tailMinimum_mono (p:=p+2) (q:=q+2) (by omega) (y::ys).length).trans (ih ht rep)
      exact Nat.mul_le_mul first rest

theorem powerSum_ge_pow (p e : ℕ) : p^e ≤ powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum]; omega

theorem index_one_le {p : ℕ} (hp : 0<p) (e : ℕ) : (1:ℚ) ≤ index p e := by
  have pos : (0:ℚ)<(p:ℚ)^e := pow_pos (by exact_mod_cast hp) _
  rw [index,le_div_iff₀ pos,one_mul]
  exact_mod_cast powerSum_ge_pow p e

theorem coordinate_one_le {xs : Coordinates} (h : ∀ x ∈ xs, 0<x.1) :
    (1:ℚ) ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons,List.prod_cons,one_mul] using
      mul_le_mul (index_one_le (h x (by simp)) x.2)
        (ih (fun y hy => h y (by simp [hy]))) (by norm_num : (0:ℚ)≤1)
        (index_nonneg x.1 x.2)

theorem tail_primes {p : ℕ} {xs : Coordinates} (h : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨_,_,hq,_,_,ht⟩ := h
    simpa using And.intro hq (ih ht)

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1)=p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1)=powerSum p (e+1)+p^(e+1+1) := rfl
      _=p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _=p*(powerSum p e+p^(e+1))+1 := by ring
      _=p*powerSum p (e+1)+1 := rfl

theorem index_mono_exponent {p : ℕ} (hp : 0<p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  have hpow : (0:ℚ)<(p:ℚ)^e := pow_pos (by exact_mod_cast hp) _
  have hpq : (0:ℚ)<p := by exact_mod_cast hp
  rw [index,index,powerSum_succ_mul]
  push_cast
  rw [pow_succ,div_le_div_iff₀ hpow (mul_pos hpow hpq)]
  nlinarith

theorem index_antitone_base {p q e : ℕ} (hp : 0<p) (hpq : p≤q) :
    index q e ≤ index p e := by
  have hpq' : (p:ℚ)≤q := by exact_mod_cast hpq
  have pp : (0:ℚ)<p := by exact_mod_cast hp
  have qq : (0:ℚ)<q := lt_of_lt_of_le pp hpq'
  have asSum (p e : ℕ) (hp : (0:ℚ)<p) :
      index p e = ∑ j ∈ range (e+1), (1/(p:ℚ))^j := by
    induction e with
    | zero => simp [index,powerSum]
    | succ e ih =>
      rw [sum_range_succ,←ih]
      dsimp [index]
      rw [powerSum_succ_mul]
      push_cast
      have hp0 : (p:ℚ)≠0 := ne_of_gt hp
      rw [one_div_pow,pow_succ]
      field_simp
  rw [asSum p e pp,asSum q e qq]
  apply sum_le_sum
  intro j hj
  exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le pp hpq') _

private def tailNum : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => p*tailNum (p+2) r

private def tailDen : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => (p-1)*tailDen (p+2) r

theorem tailDen_pos {p : ℕ} (hp : 1<p) (r : ℕ) : 0<tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem tailUpper_eq {p : ℕ} (hp : 1<p) (r : ℕ) :
    tailUpper p r = (tailNum p r:ℚ)/(tailDen p r:ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper,tailNum,tailDen]
  | succ r ih =>
    rw [tailUpper,ih (by omega)]
    simp only [limitingIndex,tailNum,tailDen,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,
      div_mul_div_comm]

end OddWeirdTinyCase1Coordinates


/-
Tail bounds of the search calculus used by the certificate checker.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

Adapted from the verified Core module of the original search (itself extending H4,
PR #149992). This file uses it for `Search (3^4*7^1) (powerSum 3 4*powerSum 7 1) 9 5`.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdTinyCase1Coordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdTinyCase1Coordinates

namespace OddWeirdTinyCase1Coordinates
open Finset
private def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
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

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

end OddWeirdTinyCase1Coordinates

namespace OddWeirdTinyCase1Coordinates
open Finset

theorem lastRepeated_of_max {xs : Coordinates} {q e : ℕ}
    (ho : xs.Pairwise (fun x y => x.1<y.1)) (mem : (q,e)∈xs)
    (max : ∀ x∈xs, x.1≤q) (rep : 2≤e) : LastRepeated xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h : (q,e)=x := by simpa using mem
      simpa [LastRepeated,←h] using rep
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ho
      have rest : (q,e)∈y::ys := by
        rcases List.mem_cons.mp mem with eq|h
        · have a := head y (by simp)
          have b := max y (by simp)
          rw [←eq] at a
          omega
        · exact h
      exact ih tail rest (fun z hz => max z (by simp [hz]))

theorem powerSum_three (a : ℕ) : 2*powerSum 3 a+1=3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [powerSum_succ_mul,pow_succ]
    omega

end OddWeirdTinyCase1Coordinates






namespace OddWeirdTinyCase1Intervals

open Finset

private def represented (D : Finset ℕ) (u : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = u

private def central (D : Finset ℕ) (L : ℕ) : Prop :=
  ∀ u, L ≤ u → u + L ≤ ∑ d ∈ D, d → represented D u

private def subsetBits : List ℕ → ℕ
  | [] => 1
  | d :: rest => let bits := subsetBits rest; bits ||| (bits <<< d)

theorem represented_of_testBit {D : List ℕ} (distinct : D.Nodup) {u : ℕ}
    (hit : (subsetBits D).testBit u = true) : represented D.toFinset u := by
  induction D generalizing u with
  | nil =>
    change (1 : ℕ).testBit u = true at hit
    have eq := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hit
    subst u
    exact ⟨∅,empty_subset _,sum_empty⟩
  | cons d rest ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp distinct
    simp only [subsetBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with without | ⟨le,withHead⟩
    · obtain ⟨S,sub,total⟩ := ih nodup without
      rw [List.toFinset_cons]
      exact ⟨S,sub.trans (subset_insert d rest.toFinset),total⟩
    · obtain ⟨S,sub,total⟩ := ih nodup withHead
      have freshS : d ∉ S := fun h => fresh (List.mem_toFinset.mp (sub h))
      rw [List.toFinset_cons]
      refine ⟨insert d S,insert_subset_insert d sub,?_⟩
      rw [sum_insert freshS,total]
      omega


end OddWeirdTinyCase1Intervals

namespace OddWeirdTinyCase1Residues

open OddWeirdTinyCase1Intervals Finset

private def prefixDivisors (n : ℕ) : List ℕ :=
  (List.range 147).filter (fun d => decide (0<d ∧ d∣n))

private def closed (n s : ℕ) : Bool :=
  let g := n.gcd s
  let bits := subsetBits (prefixDivisors n)
  decide (74≤g) || (decide (3<g) && (List.range (146/g+1)).all fun k => bits.testBit (g*k))

private theorem singleDivisor {b g E : ℕ} (bPos : 0<b) (hi : E<147) (pos : 0<E)
    (large : 74≤g) (base : g∣b) (excess : g∣E) : ∃ S⊆b.divisors,∑ d∈S,d=E := by
  obtain ⟨k,eq⟩ := excess
  have one : k=1 := by
    by_contra! h
    have two : 2≤k := by
      by_contra! lt
      have zero : k=0 := by omega
      simp [zero] at eq
      omega
    have bigger := Nat.mul_le_mul large two
    omega
  refine ⟨{g},?_,by simpa [one] using eq.symm⟩
  exact Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨base,bPos.ne'⟩)

theorem closed_sound {n s b E : ℕ} (checked : closed n s=true) (prefixDivides : n∣b) (bPos : 0<b)
    (pos : 0<E) (small : E<147) (divides : n.gcd s∣E) : ∃ S⊆b.divisors,∑ d∈S,d=E := by
  let g := n.gcd s
  have base : g∣b := (Nat.gcd_dvd_left _ _).trans prefixDivides
  simp only [closed,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  rcases checked with large | ⟨gPos,table⟩
  · exact singleDivisor bPos small pos large base divides
  · change (List.range (146/g+1)).all (fun k => (subsetBits (prefixDivisors n)).testBit (g*k)) = true at table
    obtain ⟨k,rfl⟩ := divides
    have kBound : k≤146/g := (Nat.le_div_iff_mul_le (by omega : 0<g)).mpr (by
      change g*k<147 at small
      rw [Nat.mul_comm]
      omega)
    have inRange : k ∈ List.range (146/g+1) := List.mem_range.mpr (Nat.lt_succ_of_le kBound)
    have hit := List.all_eq_true.mp table k inRange
    obtain ⟨S,sub,total⟩ := represented_of_testBit (List.nodup_range.filter _) hit
    refine ⟨S,?_,total⟩
    intro d mem
    have recorded : d∈prefixDivisors n := List.mem_toFinset.mp (sub mem)
    have dvd : d∣n := (decide_eq_true_eq.mp (List.mem_filter.mp recorded).2).2
    exact Nat.mem_divisors.mpr ⟨dvd.trans prefixDivides,bPos.ne'⟩

end OddWeirdTinyCase1Residues


namespace OddWeirdTinyCase1Terminal

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => powerSum p e + p^(e+1)

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1) = p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1) = powerSum p (e+1)+p^(e+1+1) := rfl
      _ = p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _ = p*(powerSum p e+p^(e+1))+1 := by ring
      _ = p*powerSum p (e+1)+1 := rfl

private def Tiny (cap b s q e : ℕ) : Prop :=
  b*q^e < cap ∧ 2*(b*q^e) < s*powerSum q e ∧ s*powerSum q e < 2*(b*q^e)+147

private theorem large_excess_mono {b s q e d : ℕ} (positive : 0 < q) (order : e ≤ d)
    (large : 2*(b*q^e)+147 ≤ s*powerSum q e) : 2*(b*q^d)+147 ≤ s*powerSum q d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
  clear order
  induction k with
  | zero => simpa using large
  | succ k ih =>
    have exp : e+(k+1) = e+k+1 := by omega
    rw [exp,pow_succ,powerSum_succ_mul]
    have scaled := Nat.mul_le_mul_right q ih
    have bound : 147 ≤ 147*q := Nat.le_mul_of_pos_right _ positive
    calc
      2*(b*(q^(e+k)*q))+147 ≤ (2*(b*q^(e+k))+147)*q := by
        simp only [add_mul,Nat.mul_assoc]
        exact Nat.add_le_add_left bound _
      _ ≤ s*powerSum q (e+k)*q := scaled
      _ ≤ s*(q*powerSum q (e+k)+1) := by
        rw [mul_add,mul_one]
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
          (Nat.le_add_right (s*powerSum q (e+k)*q) s)

/-- Start at exponent two. Stop as soon as the size cap fails or the excess is positive. -/
private def checkPowers (cap b s q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, e =>
      if cap ≤ b*q^e then true
      else if 2*(b*q^e) < s*powerSum q e then decide (2*(b*q^e)+147 ≤ s*powerSum q e)
      else checkPowers cap b s q fuel (e+1)

theorem checkPowers_sound {cap b s q fuel e : ℕ} (positive : 0 < q)
    (check : checkPowers cap b s q fuel e = true) : ∀ d ≥ e, ¬ Tiny cap b s q d := by
  induction fuel generalizing e with
  | zero => simp [checkPowers] at check
  | succ fuel ih =>
    intro d later tiny
    by_cases capEx : cap ≤ b*q^e
    · have large := capEx.trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_right positive later))
      exact (not_lt_of_ge large) tiny.1
    · by_cases goes : 2*(b*q^e) < s*powerSum q e
      · have large : 2*(b*q^e)+147 ≤ s*powerSum q e := by simpa [checkPowers,capEx,goes] using check
        exact (not_lt_of_ge (large_excess_mono positive later large)) tiny.2.2
      · have step : checkPowers cap b s q fuel (e+1) = true := by simpa [checkPowers,capEx,goes] using check
        by_cases same : d=e
        · subst d
          exact goes tiny.2.1
        · exact ih step d (by omega) tiny

private def lastPrime (b s : ℕ) : ℕ := 2*(s-b)/(2*b-s)+2

theorem lastPrime_eq {b s q : ℕ} (low : b ≤ s) (high : s ≤ 2*b)
    (given : (q:ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2) : q = lastPrime b s := by
  have converted : (lastPrime b s : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 := by
    unfold lastPrime
    push_cast [Nat.cast_sub low,Nat.cast_sub high]
    rfl
  exact_mod_cast given.trans converted.symm

/-- Advance the current number and its divisor sum by one exponent. -/
private def checkPowersRec (cap q s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, n, t =>
      if cap ≤ n then true
      else if 2*n < t then decide (2*n+147 ≤ t)
      else checkPowersRec cap q s fuel (n*q) (t*q+s)

private theorem checkPowersRec_eq (cap b s q fuel e : ℕ) :
    checkPowersRec cap q s fuel (b*q^e) (s*powerSum q e) = checkPowers cap b s q fuel e := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    have nextN : b*q^e*q = b*q^(e+1) := by rw [pow_succ,Nat.mul_assoc]
    have nextSum : s*powerSum q e*q+s = s*powerSum q (e+1) := by
      rw [powerSum_succ_mul]
      ring
    simp only [checkPowersRec,checkPowers,nextN,nextSum,ih]

private def checkTerminal (cap b s p : ℕ) : Bool :=
  let q := lastPrime b s
  decide (q < p) || checkPowersRec cap q s 44 (b*q^2) (s*powerSum q 2)

theorem checkTerminal_sound {cap b s p q e : ℕ} (check : checkTerminal cap b s p = true)
    (low : b ≤ s) (high : s ≤ 2*b) (qEq : (q:ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2)
    (lowerPrime : p ≤ q) (exponent : 2 ≤ e) : ¬ Tiny cap b s q e := by
  have eq := lastPrime_eq low high qEq
  unfold checkTerminal at check
  rw [← eq] at check
  simp only [checkPowersRec_eq,Bool.or_eq_true,decide_eq_true_eq] at check
  rcases check with tooSmall | powers
  · exact (not_lt_of_ge lowerPrime tooSmall).elim
  · have positive : 0 < q := by
      rw [eq,lastPrime]
      exact Nat.zero_lt_succ _
    exact checkPowers_sound positive powers e exponent

end OddWeirdTinyCase1Terminal

namespace OddWeirdTinyCase1Arithmetic

private def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, p => decide (n%p ≠ 0) && trial n fuel (p+1)

private theorem trial_true (n fuel p : ℕ) : trial n fuel p = true ↔
    ∀ d, p ≤ d → d < p+fuel → ¬ d ∣ n := by
  induction fuel generalizing p with
  | zero =>
    simp only [trial,true_iff,Nat.add_zero]
    intro d lo hi
    omega
  | succ fuel ih =>
    have noFactor : n%p ≠ 0 ↔ ¬ p ∣ n := not_congr Nat.dvd_iff_mod_eq_zero.symm
    simp only [trial,Bool.and_eq_true,decide_eq_true_eq,noFactor,ih]
    constructor
    · rintro ⟨first,rest⟩ d lo hi
      by_cases same : d=p
      · exact same ▸ first
      · exact rest d (by omega) (by omega)
    · intro all
      exact ⟨all p (by omega) (by omega),fun d lo hi => all d (by omega) (by omega)⟩

private def primeTest (n : ℕ) : Bool := decide (2 ≤ n) && trial n (Nat.sqrt n-1) 2

theorem primeTest_true (n : ℕ) : primeTest n = true ↔ n.Prime := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,trial_true,Nat.prime_def_le_sqrt]
  constructor
  · exact fun ⟨minimum,trialPass⟩ => ⟨minimum,fun d lo hi => trialPass d lo (by omega)⟩
  · exact fun ⟨minimum,noDivisor⟩ => ⟨minimum,fun d lo hi => noDivisor d lo (by omega)⟩

end OddWeirdTinyCase1Arithmetic

namespace OddWeirdTinyCase1Floors

open OddWeirdTinyCase1Coordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdTinyCase1Arithmetic.primeTest p then p else advance fuel (p+1)

private theorem advance_ge (p fuel : ℕ) : p ≤ advance fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [advance]
    split
    · rfl
    · exact (Nat.le_succ p).trans (ih _)

private theorem advance_le {p q : ℕ} (bound : p ≤ q) (prime : Nat.Prime q) (fuel : ℕ) :
    advance fuel p ≤ q := by
  induction fuel generalizing p with
  | zero => exact bound
  | succ fuel ih =>
    rw [advance]
    split
    · exact bound
    · rename_i composite
      have different : p ≠ q := by
        rintro rfl
        exact composite ((OddWeirdTinyCase1Arithmetic.primeTest_true p).mpr prime)
      exact ih (by omega)

private theorem weaken {p q : ℕ} {xs : Coordinates} (bound : p ≤ q) (fit : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    rcases x with ⟨r,e⟩
    exact ⟨bound.trans fit.1,fit.2⟩

private def minimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => (advance 32 p)^2
  | p, r+2 => let q := advance 32 p; q*minimum (q+1) (r+1)

private def ceiling : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; limitingIndex q*ceiling (q+1) r

theorem minimum_mono_length {p : ℕ} (positive : 1 ≤ p) : Monotone (minimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero =>
    have qpos := positive.trans (advance_ge p 32)
    simpa only [minimum,one_pow] using Nat.pow_le_pow_left qpos 2
  | one =>
    have near := advance_ge (advance 32 p+1) 32
    have after : advance 32 p ≤ (advance 32 (advance 32 p+1))^2 :=
      (Nat.le_succ _).trans (near.trans (Nat.le_self_pow (by decide) _))
    simpa only [minimum,pow_two] using Nat.mul_le_mul_left (advance 32 p) after
  | more r _ ih =>
    simpa only [minimum] using Nat.mul_le_mul_left (advance 32 p) (ih (p:=advance 32 p+1) (by omega))

theorem minimum_le {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) (rep : LastRepeated xs) :
    minimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [minimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,positive,rest⟩ := fit
    have lower := advance_le hpq prime 32
    cases xs with
    | nil =>
      have product := (Nat.pow_le_pow_left lower 2).trans (Nat.pow_le_pow_right prime.pos rep)
      simpa [minimum,number] using product
    | cons y ys =>
      have base := lower.trans (Nat.le_self_pow positive.ne' q)
      have tail := ih (weaken (by omega : advance 32 p+1 ≤ q+2) rest) rep
      exact Nat.mul_le_mul base tail

theorem ceiling_nonneg {p : ℕ} (positive : 1 < p) (r : ℕ) : 0 ≤ ceiling p r := by
  induction r generalizing p with
  | zero => simp [ceiling]
  | succ r ih =>
    have qpos := positive.trans_le (advance_ge p 32)
    exact mul_nonneg (limitingIndex_nonneg qpos) (ih (by omega))

theorem prod_le_ceiling {p : ℕ} {xs : Coordinates} (positive : 1 < p) (fit : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ ceiling p xs.length := by
  induction xs generalizing p with
  | nil => simp [ceiling]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,_,rest⟩ := fit
    have lower := advance_le hpq prime 32
    have qpos := positive.trans_le (advance_ge p 32)
    have first := (index_le_limitingIndex (e:=e) prime.one_lt).trans (limitingIndex_antitone qpos lower)
    have tail := ih (by omega : 1 < advance 32 p+1) (weaken (by omega : advance 32 p+1 ≤ q+2) rest)
    exact mul_le_mul first tail (coordinate_prod_nonneg xs) (limitingIndex_nonneg qpos)

theorem feasible {m s p : ℕ} {xs : Coordinates} {C : ℚ} (mPos : 0 < m) (pPos : 1 < p)
    (cover : (s:ℚ)/m ≤ C) (fit : TailFits p xs) (rep : LastRepeated xs)
    (size : m*number xs < 10^21) (abundant : 2*(m*number xs) < s*divisorSum xs) :
    m*minimum p xs.length < 10^21 ∧ 2 < C*ceiling p xs.length := by
  refine ⟨(Nat.mul_le_mul_left m (minimum_le fit rep)).trans_lt size,?_⟩
  have positive : 0 < m*number xs := Nat.mul_pos mPos (number_pos (tail_primes fit))
  have ratio : (2:ℚ) < ((s*divisorSum xs:ℕ):ℚ)/((m*number xs:ℕ):ℚ) := by
    rw [lt_div_iff₀ (by exact_mod_cast positive)]
    exact_mod_cast abundant
  have rearranged : ((s*divisorSum xs:ℕ):ℚ)/((m*number xs:ℕ):ℚ) =
      (s:ℚ)/m * (xs.map fun x => index x.1 x.2).prod := by
    rw [coordinate_index_eq]
    push_cast
    rw [div_mul_div_comm]
  rw [rearranged] at ratio
  exact ratio.trans_le (mul_le_mul cover (prod_le_ceiling pPos fit)
    (coordinate_prod_nonneg xs) (le_trans (by positivity) cover))

private def possible (base p r : ℕ) (upper : ℚ) : Prop :=
  base*minimum p r < 10^21 ∧ 2 < upper*ceiling p r

private instance (base p r : ℕ) (upper : ℚ) : Decidable (possible base p r upper) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem firstPrimeBelowNineteen (r : ℕ) (rLo : 5 ≤ r) (rHi : r ≤ 12) :
    ¬ possible (3^8) 19 r (3/2) := by
  interval_cases r <;> decide +kernel

theorem afterFiveBelowOneHundredFive (r : ℕ) (rLo : 4 ≤ r) (rHi : r ≤ 13) :
    ¬ possible (3^5*5) 105 r (15/8) := by
  interval_cases r <;> decide +kernel

theorem boundSecondPrime (p r : ℕ) (pCases : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17)
    (rLo : 4 ≤ r) (rHi : r ≤ 11) :
    let cutoff := if p=7 then 47 else if p=11 then 31 else 29
    ¬ possible (3^8*p) cutoff r ((3/2)*(p:ℚ)/(p-1)) := by
  rcases pCases with rfl | rfl | rfl | rfl <;> interval_cases r <;> decide +kernel

theorem specialPairLength (r : ℕ) (rLo : 3 ≤ r) (rHi : r ≤ 11) :
    possible (3^8*17*23) 25 r ((3/2)*(17/16)*(23/22)) → r = 7 := by
  interval_cases r <;> decide +kernel

theorem specialPairThirdPrime : ¬ possible (3^8*17*23) 31 7 ((3/2)*(17/16)*(23/22)) := by
  decide +kernel

theorem specialPairImpossible (a b c : ℕ) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (size : 3^8*17^a*23^b*29^c*minimum 31 6 < 10^21)
    (abundance : 2 < (3/2)*index 17 a*index 23 b*index 29 c*ceiling 31 6) : False := by
  have excludes (a0 b0 c0 : ℕ) (ha : a0 ≤ a) (hb : b0 ≤ b) (hc : c0 ≤ c)
      (large : 10^21 ≤ 3^8*17^a0*23^b0*29^c0*minimum 31 6) : False := by
    exact size.not_ge (large.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha))
        (Nat.pow_le_pow_right (by decide) hb)) (Nat.pow_le_pow_right (by decide) hc))))
  have aSmall : a ≤ 2 := by
    by_contra! h
    exact excludes 3 1 1 (by omega) bp cp (by decide +kernel)
  have bSmall : b ≤ 2 := by
    by_contra! h
    exact excludes 1 3 1 ap (by omega) cp (by decide +kernel)
  have cSmall : c ≤ 2 := by
    by_contra! h
    exact excludes 1 1 3 ap bp (by omega) (by decide +kernel)
  interval_cases a <;> interval_cases b <;> interval_cases c
  all_goals
    first
    | exact abundance.not_ge (by decide +kernel)
    | exact size.not_ge (by decide +kernel)

end OddWeirdTinyCase1Floors

namespace OddWeirdTinyCase1Floors

open OddWeirdTinyCase1Coordinates

private def numerator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; q * numerator (q+1) r

private def denominator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; (q-1) * denominator (q+1) r

theorem denominator_pos {p : ℕ} (pPos : 1<p) (r : ℕ) : 0<denominator p r := by
  induction r generalizing p with
  | zero => simp [denominator]
  | succ r ih =>
    have lower := advance_ge p 32
    exact Nat.mul_pos (by omega) (ih (by omega))

theorem ceiling_eq {p : ℕ} (pPos : 1<p) (r : ℕ) :
    ceiling p r = (numerator p r : ℚ) / denominator p r := by
  induction r generalizing p with
  | zero => simp [ceiling,numerator,denominator]
  | succ r ih =>
    have lower := advance_ge p 32
    simp only [ceiling,numerator,denominator]
    rw [ih (by omega), limitingIndex, div_mul_div_comm]
    push_cast [Nat.cast_sub (show 1 ≤ advance 32 p by omega)] <;> rfl

end OddWeirdTinyCase1Floors

namespace OddWeirdTinyCase1Floors

private def encodedAdvances : ℕ := 3191625899939981136322454631748419334970917974506736574612983370178193977180316812787976688361892203146826282547449566601237215519168548374386683986351410594246259041121277553776543614676147861983572849396882957225696403213078033900601724017588416118087027517633111768191950734066320479457603099103851293676033297127083704932050177099802495045704163485761763530689597527492571039449919010766292961213442506238901305382749968191918150216368681407441160353745903501121333304440922561516675446816816340987786730079781180766964051102891873232044308343197117818737724411904283879287784282348372704147310924898002130280660216044620948028370320944927170764284921758026975504426010964334919836093549803816800716531037651880919521199481947762079018442382984163559382449317971546686795680806606428611315329915833458761406074432668596550864685543662426377033924760229771272852677240689761123636706199990503145825684750324642252531871762161692943033346688180245916746927623476475798360689874775086762598150635357794252980780728464747741668622827104147474666806212222535700624144631309950898997052824903437944370757470172802943932193612781031804565991559021350898103088121474206549514838227124359365079418430352575673032762014869985921921435158173540578157847318414599326319831566840541138818358987531435208764160557243893568432748560648733536231330542902921304017647770750550935048655787982039293862675053401083272952212467721132966399142165839252874688241656038780232145835483835555884030312328496915496788277591286968855450297186788870957225188263908663855268119592359019536436894758291327802631678557987586903350854065089027466882006639617364450450038471548389601535327409089085956217628639482327957473119021120226339051702972138093564257192972813700722784176915414096961320971856797608432835468445089428283676195502871178353955178391364100130591232549176684680747986529006278912770429618405340817970907196346367770820679272711332359516871679731404343398543020420372881850172609919125705991267982040246152488447235809729234441984568282197709326325245057792603681629111078023457221366579960091297371520731497362572140565008431817190879448281923218454861994318379920707062658787611324717625453955606795881526006623170764896070833153499092386555780282576003788358354130478817295290077791903899733564144501186777822775874311737682711752467251979011724055525121318046672217823458788119585782085484285733663049957682401471491878177901719302236821414108704703136061888870929746091154493018935504335702359275662892903556217272445469456011320285679791990695068251062492956821815628917585976830916156630569826988996034376833897290139013583779254605085550299226133625675010192011094047968016689340279763218129277334974264078249733827801751985163962075761622913979256079766459183446695020730676708174822123921655997166937905205707997100022919895533306833391941382717557095952686906663386539523901990743705227517833372735952518943312076177625014010432364590603918333941628919719170855935655385045358218291038988959118784896024102902242133346570130982742449637442067858455281772728083564501966378679617505148086494935408403269004230805247236301980564419246719060268749797349868210980116197477524876738336554782402778529049099351234365311139526068582580985116312358916565990947915065959096133117532227666375531650156660741940002698049355997566684093244777297777735898213442696576979619575130536800323461138970841090

private def tableAdvance (p : ℕ) : ℕ := (encodedAdvances >>> (11*p)) % 2048

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tableChecked :
    (List.range 1024).all (fun p => decide (tableAdvance p = advance 32 p)) = true := by decide +kernel

private def cachedAdvance (p : ℕ) : ℕ :=
  if p < 1024 then tableAdvance p else advance 32 p

private theorem cachedAdvance_eq (p : ℕ) : cachedAdvance p = advance 32 p := by
  unfold cachedAdvance
  split
  · rename_i small
    exact decide_eq_true_eq.mp (List.all_eq_true.mp tableChecked p (List.mem_range.mpr small))
  · rfl

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdTinyCase1Arithmetic.primeTest p = true := by
  change (if OddWeirdTinyCase1Arithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdTinyCase1Arithmetic.primeTest p = true
  by_cases test : OddWeirdTinyCase1Arithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdTinyCase1Arithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdTinyCase1Arithmetic.primeTest_true]
  · exact OddWeirdTinyCase1Arithmetic.primeTest_true p

private def cachedMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => (cachedAdvance p)^2
  | p, r+2 => let q := cachedAdvance p; q*cachedMinimum (q+1) (r+1)

private def cachedNumerator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := cachedAdvance p; q*cachedNumerator (q+1) r

private def cachedDenominator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := cachedAdvance p; (q-1)*cachedDenominator (q+1) r

theorem cachedMinimum_eq (p r : ℕ) : cachedMinimum p r = minimum p r := by
  induction r using Nat.twoStepInduction generalizing p with
  | zero => rfl
  | one => simp [cachedMinimum,minimum,cachedAdvance_eq]
  | more r _ ih => simp only [cachedMinimum,minimum,cachedAdvance_eq,ih]

theorem cachedNumerator_eq (p r : ℕ) : cachedNumerator p r = numerator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [cachedNumerator,numerator,cachedAdvance_eq,ih]

theorem cachedDenominator_eq (p r : ℕ) : cachedDenominator p r = denominator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [cachedDenominator,denominator,cachedAdvance_eq,ih]

end OddWeirdTinyCase1Floors

namespace OddWeirdTinyCase1Arithmetic

open OddWeirdTinyCase1Coordinates OddWeirdTinyCase1Floors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdTinyCase1Terminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdTinyCase1Terminal.Tiny (10^21) b s q e

/-- The first `r` remaining factors belong to the base. The last factor is repeated. -/
private def Search (n s p r : ℕ) : Prop :=
  ∀ xs : Coordinates, xs.length = r → ∀ q e : ℕ, 2 ≤ e →
    TailFits p (xs ++ [(q,e)]) → ¬ Candidate (n*number xs) (s*divisorSum xs) q e

private def Power (n s p e r : ℕ) : Prop :=
  ∀ a, e ≤ a → Search (n*p^a) (s*powerSum p a) (p+2) r

private theorem last_repeated (xs : Coordinates) {q e : ℕ} (rep : 2 ≤ e) :
    LastRepeated (xs ++ [(q,e)]) := by
  induction xs with
  | nil => simpa [LastRepeated] using rep
  | cons x xs ih =>
    cases xs with
    | nil => simpa [LastRepeated] using rep
    | cons y ys => simpa [LastRepeated] using ih

private theorem samePowerSum (q e : ℕ) : OddWeirdTinyCase1Terminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdTinyCase1Terminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdTinyCase1Terminal.powerSum q e := by
  rw [divisorSum_append,samePowerSum]
  simp [divisorSum]

theorem close_size {n s p r : ℕ} (bound : 10^21 ≤ n*minimum p (r+1)) :
    Search n s p r := by
  intro xs count q e repeated fits candidate
  have size := minimum_le fits (last_repeated xs repeated)
  simp only [List.length_append,List.length_singleton,count,totalNumber] at size
  have total := bound.trans (Nat.mul_le_mul_left n size)
  have actual := candidate.2.2.2.2.1
  simp only [Nat.mul_assoc] at actual
  exact (not_lt_of_ge total) actual

private theorem number_le_sigma (xs : Coordinates) : number xs ≤ divisorSum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [number_cons,divisorSum,List.map_cons,List.prod_cons] at ⊢ ih
    exact Nat.mul_le_mul (powerSum_ge_pow x.1 x.2) ih

theorem close_high {n s p r : ℕ} (bound : 2*n ≤ s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  have le := Nat.mul_le_mul bound (number_le_sigma xs)
  simp only [Nat.mul_assoc] at le
  exact (not_le_of_gt candidate.2.2.1) le

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdTinyCase1Residues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdTinyCase1Terminal.powerSum q e
  have lt : twice<total := candidate.2.2.2.2.2.1
  have cap : total<twice+147 := candidate.2.2.2.2.2.2
  have basePos : 0<base := by have := candidate.2.2.1; omega
  have intoBase : a∣base := first.trans (dvd_mul_right _ _)
  have gNum : g∣base := (Nat.gcd_dvd_left _ _).trans intoBase
  have gSum : g∣sigma := (Nat.gcd_dvd_right _ _).trans (second.trans (dvd_mul_right _ _))
  have gTwice : g∣twice := dvd_mul_of_dvd_right (gNum.trans (dvd_mul_right _ _)) _
  have gTotal : g∣total := gSum.trans (dvd_mul_right _ _)
  have positive : 0<total-twice := by omega
  have small : total-twice<147 := by omega
  exact candidate.1 (OddWeirdTinyCase1Residues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdTinyCase1Residues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdTinyCase1Residues.closed n s=true) : Power n s p e r := by
  intro a _
  exact close_common check (dvd_mul_right _ _) (dvd_mul_right _ _)

private theorem prefix_index (n s : ℕ) (xs : Coordinates) :
    ((s*divisorSum xs:ℕ):ℚ)/((n*number xs:ℕ):ℚ) =
      (s:ℚ)/n * (xs.map fun x => index x.1 x.2).prod := by
  rw [coordinate_index_eq]
  push_cast
  rw [div_mul_div_comm]

theorem close_low {n s p r : ℕ} (positive : 1 < p)
    (bound : s*numerator p (r+1) ≤ 2*n*denominator p (r+1)) : Search n s p r := by
  intro xs count q e repeated fits candidate
  let tail := xs ++ [(q,e)]
  have length : tail.length = r+1 := by simp [tail,count]
  have hn : 0<n := by
    by_contra! h
    have zero : n=0 := by omega
    have absurd := candidate.2.2.1
    simp [zero] at absurd
  have denom : 0<n*denominator p (r+1) := Nat.mul_pos hn (denominator_pos positive _)
  have upper : (s:ℚ)/n * ceiling p (r+1) ≤ 2 := by
    rw [ceiling_eq positive _, div_mul_div_comm]
    have pos : (0:ℚ) < n*denominator p (r+1) := by exact_mod_cast denom
    rw [div_le_iff₀ pos]
    exact_mod_cast (show s*numerator p (r+1) ≤ 2*(n*denominator p (r+1)) by
      simpa only [Nat.mul_assoc] using bound)
  have ratio := prod_le_ceiling positive fits
  change (tail.map fun x => index x.1 x.2).prod ≤ ceiling p tail.length at ratio
  rw [length] at ratio
  have limit := (mul_le_mul_of_nonneg_left ratio (show 0≤(s:ℚ)/n by positivity)).trans upper
  have actual := candidate.2.2.2.2.2.1
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdTinyCase1Terminal.powerSum q e at actual
  have full : 2*(n*number tail) < s*divisorSum tail := by
    simpa only [tail,totalNumber,totalSigma,Nat.mul_assoc] using actual
  have nTail : 0<n*number tail := Nat.mul_pos hn (number_pos (tail_primes fits))
  have excessive : (2:ℚ) < ((s*divisorSum tail:ℕ):ℚ)/((n*number tail:ℕ):ℚ) := by
    rw [lt_div_iff₀ (by exact_mod_cast nTail)]
    exact_mod_cast full
  rw [prefix_index] at excessive
  exact (not_lt_of_ge limit) excessive

private theorem prefix_high_mono (n s p : ℕ) {e a : ℕ} (order : e≤a)
    (bound : 2*(n*p^e) ≤ s*powerSum p e) : 2*(n*p^a) ≤ s*powerSum p a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
  clear order
  induction k with
  | zero => simpa using bound
  | succ k ih =>
    have exp : e+(k+1)=e+k+1 := by omega
    rw [exp,pow_succ,powerSum_succ_mul]
    calc
      2*(n*(p^(e+k)*p)) = (2*(n*p^(e+k)))*p := by ac_rfl
      _ ≤ (s*powerSum p (e+k))*p := Nat.mul_le_mul_right p ih
      _ = s*(p*powerSum p (e+k)) := by ac_rfl
      _ ≤ s*(p*powerSum p (e+k)+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem close_power_high {n s p e r : ℕ} (bound : 2*(n*p^e) ≤ s*powerSum p e) :
    Power n s p e r := by
  intro a order
  exact close_high (prefix_high_mono n s p order bound)

theorem close_power_size {n s p e r : ℕ} (positive : 0 < p)
    (bound : 10^21 ≤ (n*p^e)*minimum (p+2) (r+1)) : Power n s p e r := by
  intro a order
  have advanced := Nat.mul_le_mul_left n (Nat.pow_le_pow_right positive order)
  exact close_size (bound.trans (Nat.mul_le_mul_right _ advanced))

theorem close_power_low {n s p e r : ℕ} (positive : 1 < p)
    (bound : s*p*numerator (p+2) (r+1) ≤ 2*n*(p-1)*denominator (p+2) (r+1)) :
    Power n s p e r := by
  intro a _
  apply close_low (by omega : 1 < p+2)
  have hp : (1:ℚ) < p := by exact_mod_cast positive
  have hp0 : 0<p := by omega
  have h := index_le_limitingIndex (p:=p) (e:=a) positive
  unfold index limitingIndex at h
  rw [div_le_div_iff₀ (pow_pos (by exact_mod_cast hp0) _) (sub_pos.mpr hp)] at h
  have geom : powerSum p a*(p-1) ≤ p*p^a := by
    exact_mod_cast (show (powerSum p a : ℚ)*((p-1:ℕ):ℚ) ≤ (p:ℚ)*(p:ℚ)^a by
      rwa [Nat.cast_sub (by omega : 1≤p),Nat.cast_one])
  have le : (s*powerSum p a*numerator (p+2) (r+1))*(p-1) ≤
      (2*(n*p^a)*denominator (p+2) (r+1))*(p-1) := by
    calc
      _ = (s*numerator (p+2) (r+1))*(powerSum p a*(p-1)) := by ac_rfl
      _ ≤ (s*numerator (p+2) (r+1))*(p*p^a) := Nat.mul_le_mul_left _ geom
      _ = (s*p*numerator (p+2) (r+1))*p^a := by ac_rfl
      _ ≤ (2*n*(p-1)*denominator (p+2) (r+1))*p^a := Nat.mul_le_mul_right _ bound
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right le (by omega : 0 < p-1)

theorem close_terminal {n s p : ℕ} (check : OddWeirdTinyCase1Terminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdTinyCase1Terminal.checkTerminal_sound check current.2.1 current.2.2.1.le
    current.2.2.2.1 lower repeated current.2.2.2.2

theorem split_power {n s p e r : ℕ}
    (fixed : Search (n*p^e) (s*powerSum p e) (p+2) r)
    (higher : Power n s p (e+1) r) : Power n s p e r := by
  intro a order
  by_cases equal : a=e
  · subst a
    exact fixed
  · exact higher a (by omega)

theorem split_prime {n s p r : ℕ} (odd : Odd p)
    (skip : Search n s (p+2) (r+1)) (take : p.Prime → Power n s p 1 r) :
    Search n s p (r+1) := by
  intro xs length q e repeated fits candidate
  cases xs with
  | nil => simp at length
  | cons x xs =>
    rcases x with ⟨p',a⟩
    obtain ⟨ordered,primeBound,prime,odd',positive,rest⟩ := fits
    by_cases same : p'=p
    · subst p'
      have size : xs.length = r := by simpa using length
      apply take prime a positive xs size q e repeated rest
      simpa only [number_cons,divisorSum,List.map_cons,List.prod_cons,Nat.mul_assoc] using candidate
    · have separated : p+2 ≤ p' := by
        obtain ⟨u,hu⟩ := odd
        obtain ⟨v,hv⟩ := odd'
        omega
      exact skip ((p',a)::xs) length q e repeated ⟨separated,primeBound,prime,odd',positive,rest⟩ candidate

theorem split_jump {n s p r B : ℕ} (oddB : Odd B) (bound : 2*n*B ≤ s*(1+B))
    (after : Search n s (B+2) (r+1)) : Search n s p (r+1) := by
  by_cases high : 2*n ≤ s
  · exact close_high high
  · intro xs length q e repeated fits candidate
    cases xs with
    | nil => simp at length
    | cons x xs =>
      rcases x with ⟨p',a⟩
      obtain ⟨ordered,primeBound,prime,odd',positive,rest⟩ := fits
      by_cases inside : p' ≤ B
      · let k := 2*n-s
        have eq : 2*n = s+k := by dsimp [k]; omega
        have boundary := bound
        rw [eq,Nat.add_mul,Nat.mul_add,Nat.mul_one] at boundary
        have gap : k*B ≤ s := by omega
        have step := (Nat.mul_le_mul_left k inside).trans gap
        have initial : 2*(n*p'^1) ≤ s*powerSum p' 1 := by
          calc
            2*(n*p'^1) = s*p' + k*p' := by rw [pow_one,← Nat.mul_assoc,eq,Nat.add_mul]
            _ ≤ s*p'+s := Nat.add_le_add_left step _
            _ = s*powerSum p' 1 := by simp [powerSum,Nat.mul_add,Nat.add_comm]
        have size : xs.length = r := by simpa using length
        apply close_power_high initial a positive xs size q e repeated rest
        simpa only [number_cons,divisorSum,List.map_cons,List.prod_cons,Nat.mul_assoc] using candidate
      · have separated : B+2 ≤ p' := by
          obtain ⟨u,hu⟩ := oddB
          obtain ⟨v,hv⟩ := odd'
          omega
        exact after ((p',a)::xs) length q e repeated ⟨separated,primeBound,prime,odd',positive,rest⟩ candidate

private def terminal (n s p : ℕ) : Bool :=
  OddWeirdTinyCase1Residues.closed n s || OddWeirdTinyCase1Terminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdTinyCase1Terminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdTinyCase1Terminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
    have prime : q.Prime := fits.2.2.1
    have result := (primeFast_true q).mpr prime
    simp [←eq,result] at composite

private inductive State where
  | scan (n s p r : ℕ)
  | power (n s p e r : ℕ)
  deriving DecidableEq

private def State.Closed : State → Prop
  | .scan n s p r => Search n s p r
  | .power n s p e r => Power n s p e r


open OddWeirdTinyCase1Coordinates OddWeirdTinyCase1Floors ArithmeticFunction Finset

private theorem noFiveBase {b q e : ℕ} (three : 3 ∣ b) (noFive : ¬ 5 ∣ b)
    (prime : q.Prime) (largest : ∀ p ∈ b.primeFactors, p < q) (repeatPower : 2 ≤ e)
    (odd : Odd (b*q^e)) (many : 5 < (b*q^e).primeFactors.card) :
    ∃ ys : Coordinates, primeCoordinates b = (3,b.factorization 3)::ys ∧
      4 ≤ ys.length ∧ TailFits 7 (ys++[(q,e)]) ∧
      PrimeCoordinates ((3,b.factorization 3)::(ys++[(q,e)])) := by
  have oddB : Odd b := odd.of_dvd_nat (dvd_mul_right _ _)
  have oddQ : Odd q := odd.of_dvd_nat ((dvd_pow_self _ (by omega)).trans (dvd_mul_left _ _))
  obtain ⟨ys,coords,minimum⟩ := primeCoordinates_three oddB three
  have cardinal : (b*q^e).primeFactors.card = b.primeFactors.card+1 := by
    rw [Nat.primeFactors_mul oddB.pos.ne' (pow_ne_zero _ prime.ne_zero),
      Nat.primeFactors_prime_pow (by omega : e ≠ 0) prime, Finset.union_singleton]
    exact Finset.card_insert_of_notMem fun mem => (Nat.lt_irrefl _) (largest q mem)
  have baseCard := primeCoordinates_length b
  rw [coords,List.length_cons] at baseCard
  have slotsLo : 4 ≤ ys.length := by omega
  have inBase (x : ℕ×ℕ) (mem : x∈ys) : x∈primeCoordinates b := by rw [coords]; simp [mem]
  have lower x (mem : x∈ys) : 7≤x.1 := by
    have five := minimum x mem
    have xOdd := primeCoordinates_odd oddB (inBase x mem)
    have neq : x.1 ≠ 5 := by
      intro eq
      have divides := (Nat.mem_primeFactors.mp (mem_primeCoordinates.mp (inBase x mem)).1).2.1
      exact noFive (by simpa only [eq] using divides)
    obtain ⟨k,hk⟩ := xOdd
    omega
  have qLarge : 7≤q := by
    cases ys with
    | nil => simp at slotsLo
    | cons x ys =>
      have mem := inBase x (by simp)
      have below := largest x.1 (mem_primeCoordinates.mp mem).1
      exact (lower x (by simp)).trans below.le
  have sorted := primeCoordinates_pairwise b
  rw [coords] at sorted
  have suffixOrder : (ys++[(q,e)]).Pairwise (fun a z => a.1<z.1) := by
    refine List.pairwise_append.mpr ⟨(List.pairwise_cons.mp sorted).2,by simp,?_⟩
    intro x hx y hy
    rw [List.mem_singleton.mp hy]
    exact largest x.1 (mem_primeCoordinates.mp (inBase x hx)).1
  have factors (x : ℕ×ℕ) (mem : x∈ys++[(q,e)]) : x.1.Prime ∧ Odd x.1 ∧ 0<x.2 := by
    rcases List.mem_append.mp mem with left | right
    · have h := inBase x left
      exact ⟨(primeCoordinates_prime_pos h).1,primeCoordinates_odd oddB h,(primeCoordinates_prime_pos h).2⟩
    · rw [List.mem_singleton.mp right]
      exact ⟨prime,oddQ,by omega⟩
  have fit : TailFits 7 (ys++[(q,e)]) := by
    refine tailFits_of_sorted (by decide) (fun x mem => ?_) factors suffixOrder
    rcases List.mem_append.mp mem with left | right
    · exact lower x left
    · simpa only [List.mem_singleton.mp right] using qLarge
  refine ⟨ys,coords,slotsLo,fit,fun x mem => ?_,List.pairwise_cons.mpr ⟨?_,suffixOrder⟩⟩
  · rcases List.mem_cons.mp mem with rfl | rest
    · exact Nat.prime_three
    · exact (factors x rest).1
  · intro x mem
    rcases List.mem_append.mp mem with left | right
    · have low := lower x left
      omega
    · rw [List.mem_singleton.mp right]
      omega

theorem prefixTinyImpossible {b q e v : ℕ} {allowed : ℕ → Prop}
    (branches : ∀ r : ℕ, 4≤r → r≤11 → allowed (r+2) → Search (3^v) (powerSum 3 v) 7 r)
    (value : b.factorization 3=v) (lower : 3≤v) (noFive : ¬ 5 ∣ b)
    (base : 1 < b) (prime : q.Prime) (coprime : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q) (repeatPower : 2 ≤ e)
    (odd : Odd (b*q^e)) (many : 5 < (b*q^e).primeFactors.card)
    (count : allowed (b*q^e).primeFactors.card)
    (smallDeficiency : 0 < (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))
    (primeEq : (q : ℤ) = 2*(∑ d ∈ b.properDivisors, (d : ℤ))/
      ((b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))+2)
    (bound : b*q^e < 10^21)
    (excessPositive : 0 < (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ))
    (noSubset : ¬∃ S⊆b.divisors,∑ d∈S,(d:ℤ)=(sigma 1 (b*q^e):ℤ)-2*((b*q^e:ℕ):ℤ))
    (excessSmall : (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ) < 147) : False := by
  have bPos : 0 < b := by omega
  have three : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bPos.ne').mpr (by omega)
  obtain ⟨ys,coords,slotsLo,fits,_⟩ := noFiveBase three noFive prime largest repeatPower odd many
  have numCoordinates : number (primeCoordinates b) = b := primeCoordinates_prod bPos.ne'
  have num : 3^v*number ys=b := by
    simpa only [coords,number_cons,value] using numCoordinates
  have cardinal : (b*q^e).primeFactors.card = b.primeFactors.card+1 := by
    rw [Nat.primeFactors_mul bPos.ne' (pow_ne_zero _ prime.ne_zero),
      Nat.primeFactors_prime_pow (by omega : e≠0) prime,Finset.union_singleton]
    exact Finset.card_insert_of_notMem fun mem => (Nat.lt_irrefl _) (largest q mem)
  have exactCount : (b*q^e).primeFactors.card=ys.length+2 := by
    have baseCard := primeCoordinates_length b
    rw [coords,List.length_cons] at baseCard
    omega
  have allowedHere : allowed (ys.length+2) := exactCount ▸ count
  have slotsHi : ys.length ≤ 11 := by
    by_contra! above
    have right := minimum_le fits (last_repeated ys repeatPower)
    simp only [List.length_append,List.length_singleton,totalNumber] at right
    have minTail := (minimum_mono_length (p:=7) (by decide)) (show 13≤ys.length+1 by omega)
    have huge : 10^21≤3^3*minimum 7 13 := by decide +kernel
    have scale := Nat.pow_le_pow_right (by decide : 0 < 3) lower
    have final : 3^3*minimum 7 13≤b*q^e := by
      calc
        _ ≤ 3^v*(number ys*q^e) := Nat.mul_le_mul scale (minTail.trans right)
        _ = _ := by rw [← Nat.mul_assoc, num]
    exact bound.not_ge (huge.trans final)
  have isCoordinates : PrimeCoordinates (primeCoordinates b) :=
    ⟨fun _ mem => (primeCoordinates_prime_pos mem).1, primeCoordinates_pairwise b⟩
  have sumB : divisorSum (primeCoordinates b) = sigma 1 b := by
    rw [divisorSum_eq isCoordinates,numCoordinates,sigma_one_apply]
  rw [coords,divisorSum,List.map_cons,List.prod_cons] at sumB
  change powerSum 3 (b.factorization 3)*divisorSum ys = _ at sumB
  rw [value] at sumB
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdTinyCase1Terminal.powerSum q e := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (coprime.pow_right _),sigma_one_apply_prime_pow prime,
      samePowerSum,powerSum_eq_sum]
  have partNat : sigma 1 b = (∑ d ∈ b.properDivisors,d)+b := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have part := congrArg (fun x : ℕ => (x:ℤ)) partNat
  push_cast at part
  have candidate : Candidate b (sigma 1 b) q e := by
    refine ⟨?_,?_,?_,?_,bound,?_,?_⟩
    · rintro ⟨S,sub,total⟩
      apply noSubset
      refine ⟨S,sub,?_⟩
      have order : 2*(b*q^e) ≤ sigma 1 (b*q^e) := by
        exact_mod_cast (show 2*((b*q^e:ℕ):ℤ)≤(sigma 1 (b*q^e):ℤ) by omega)
      rw [← Nat.cast_sum,total,← sumMul,Int.ofNat_sub order]
      push_cast <;> rfl
    · omega
    · exact_mod_cast (show (sigma 1 b : ℤ) < 2*(b:ℤ) by linarith)
    · convert primeEq using 2 <;> congr 1 <;> linarith
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdTinyCase1Terminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdTinyCase1Terminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdTinyCase1Arithmetic

namespace OddWeirdTinyCase1Arithmetic
open OddWeirdTinyCase1Coordinates
open OddWeirdTinyCase1Floors OddWeirdTinyCase1Residues

/-
A faster evaluator for the same certificates, with its own soundness proof.
Cheap bounds run first, the divisor table uses odd divisors only, and small
primes are read from a bitmap. Written with Claude Code.
-/

private def fbits (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | f+1, d, b => cond (Nat.beq (n%d) 0) (fbits n f (d+2) (b ||| b <<< d)) (fbits n f (d+2) b)
private def fall (g b : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => cond (Nat.beq ((b >>> (g*k)) % 2) 1) (fall g b k) false
private def fclosed (n s : ℕ) : Bool :=
  cond (Nat.ble 74 (Nat.gcd n s)) true (cond (Nat.ble (Nat.gcd n s) 3) false
    (fall (Nat.gcd n s) (fbits n 73 1 1) (146/(Nat.gcd n s)+1)))
private def fadv (p : ℕ) : ℕ := cond (Nat.ble 1024 p) (advance 32 p) ((encodedAdvances >>> (11*p)) % 2048)
private def fmin : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, p => Nat.rec ((fadv p)^2) (fun _ _ => fadv p * fmin r (fadv p+1)) r
private def fnum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, p => fadv p * fnum r (fadv p+1)
private def fden : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, p => (fadv p-1) * fden r (fadv p+1)
private def fterm (n s p : ℕ) : Bool :=
  OddWeirdTinyCase1Terminal.checkTerminal (10^21) n s p || (fclosed n s || !(primeFast (OddWeirdTinyCase1Terminal.lastPrime n s)))
private def fsimple : State → Bool
  | .scan n s p r => Nat.ble (2*n) s || (Nat.ble (10^21) (n*fmin (r+1) p) ||
      ((Nat.ble 2 p && Nat.ble (s*fnum (r+1) p) (2*n*fden (r+1) p)) || fclosed n s))
  | .power n s p e r => Nat.ble (2*(n*p^e)) (s*powerSum p e) ||
      ((Nat.ble 1 p && Nat.ble (10^21) ((n*p^e)*fmin (r+1) (p+2))) ||
      ((Nat.ble 2 p && Nat.ble (s*p*fnum (r+1) (p+2)) (2*n*(p-1)*fden (r+1) (p+2))) || fclosed n s))
private theorem fbits_sound {n : ℕ} (nPos : 0 < n) : ∀ (f d b : ℕ), 0 < d →
    (∀ u, b.testBit u = true → ∃ S ⊆ n.divisors, (∀ x ∈ S, x < d) ∧ ∑ x ∈ S, x = u) →
    ∀ u, (fbits n f d b).testBit u = true → ∃ S ⊆ n.divisors, ∑ x ∈ S, x = u := by
  intro f
  induction f with
  | zero =>
    intro d b _ inv u hit
    obtain ⟨S,sub,_,total⟩ := inv u hit
    exact ⟨S,sub,total⟩
  | succ f ih =>
    intro d b dPos inv u hit
    have weaker : ∀ u, b.testBit u = true →
        ∃ S ⊆ n.divisors, (∀ x ∈ S, x < d+2) ∧ ∑ x ∈ S, x = u := by
      intro v hv
      obtain ⟨S,sub,small,total⟩ := inv v hv
      exact ⟨S,sub,fun x hx => (small x hx).trans (by omega),total⟩
    rw [fbits] at hit
    cases test : Nat.beq (n%d) 0 with
    | false =>
      rw [test] at hit
      exact ih (d+2) b (by omega) weaker u hit
    | true =>
      rw [test] at hit
      refine ih (d+2) (b ||| b <<< d) (by omega) ?_ u hit
      intro v hv
      simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
        decide_eq_true_eq] at hv
      rcases hv with old | ⟨le,new⟩
      · exact weaker v old
      · obtain ⟨S,sub,small,total⟩ := inv _ new
        have fresh : d ∉ S := fun h => (lt_irrefl d) (small d h)
        have dvd : d ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true test)
        refine ⟨insert d S,?_,?_,?_⟩
        · exact Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd,nPos.ne'⟩) sub
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · omega
          · exact (small x hx).trans (by omega)
        · rw [Finset.sum_insert fresh,total]
          omega

private theorem fall_sound {g b : ℕ} : ∀ {m : ℕ}, fall g b m = true → ∀ k < m, b.testBit (g*k) = true := by
  intro m
  induction m with
  | zero => intro _ k hk; omega
  | succ m ih =>
    intro check k hk
    rw [fall] at check
    cases test : Nat.beq ((b >>> (g*m)) % 2) 1 with
    | false => rw [test] at check; exact absurd check (by simp)
    | true =>
      rw [test] at check
      by_cases same : k = m
      · subst same
        have bit := Nat.eq_of_beq_eq_true test
        rw [Nat.testBit_eq_decide_div_mod_eq,← Nat.shiftRight_eq_div_pow]
        exact decide_eq_true bit
      · exact ih check k (by omega)

private theorem fclosed_sound {n s b E : ℕ} (checked : fclosed n s=true) (prefixDivides : n∣b) (bPos : 0<b)
    (pos : 0<E) (small : E<147) (divides : n.gcd s∣E) : ∃ S⊆b.divisors,∑ d∈S,d=E := by
  have nPos : 0 < n := Nat.pos_of_dvd_of_pos prefixDivides bPos
  have base : n.gcd s∣b := (Nat.gcd_dvd_left _ _).trans prefixDivides
  rw [fclosed] at checked
  cases large : Nat.ble 74 (Nat.gcd n s) with
  | true => exact singleDivisor bPos small pos (Nat.le_of_ble_eq_true large) base divides
  | false =>
    rw [large] at checked
    cases tiny : Nat.ble (Nat.gcd n s) 3 with
    | true => rw [tiny] at checked; exact absurd checked (by simp)
    | false =>
      rw [tiny] at checked
      have gPos : 0 < n.gcd s := Nat.gcd_pos_of_pos_left _ nPos
      obtain ⟨k,rfl⟩ := divides
      have kBound : k ≤ 146/n.gcd s := (Nat.le_div_iff_mul_le gPos).mpr (by
        rw [Nat.mul_comm]; omega)
      have hit := fall_sound checked k (Nat.lt_succ_of_le kBound)
      obtain ⟨S,sub,total⟩ := fbits_sound nPos 73 1 1 (by decide) (by
        intro u hu
        have eq := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hu
        subst eq
        exact ⟨∅,Finset.empty_subset _,by simp,by simp⟩) _ hit
      exact ⟨S,sub.trans (Nat.divisors_subset_of_dvd bPos.ne' prefixDivides),total⟩

private theorem fclose_common {a b n s p r : ℕ} (check : fclosed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdTinyCase1Terminal.powerSum q e
  have lt : twice<total := candidate.2.2.2.2.2.1
  have cap : total<twice+147 := candidate.2.2.2.2.2.2
  have basePos : 0<base := by have := candidate.2.2.1; omega
  have intoBase : a∣base := first.trans (dvd_mul_right _ _)
  have gNum : g∣base := (Nat.gcd_dvd_left _ _).trans intoBase
  have gSum : g∣sigma := (Nat.gcd_dvd_right _ _).trans (second.trans (dvd_mul_right _ _))
  have gTwice : g∣twice := dvd_mul_of_dvd_right (gNum.trans (dvd_mul_right _ _)) _
  have gTotal : g∣total := gSum.trans (dvd_mul_right _ _)
  have positive : 0<total-twice := by omega
  have small : total-twice<147 := by omega
  exact candidate.1 (fclosed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem fadv_eq (p : ℕ) : fadv p = advance 32 p := by
  rw [← cachedAdvance_eq,fadv]
  cases test : Nat.ble 1024 p with
  | true =>
    have large := Nat.le_of_ble_eq_true test
    simp only [cond_true,cachedAdvance,if_neg (not_lt_of_ge large)]
  | false =>
    have small : p < 1024 := by
      by_contra! large
      rw [Nat.ble_eq_true_of_le large] at test
      exact absurd test (by simp)
    simp only [cond_false,cachedAdvance,if_pos small,tableAdvance]

private theorem fmin_eq (r p : ℕ) : fmin r p = minimum p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    cases r with
    | zero => simp only [fmin,minimum,fadv_eq]
    | succ r => simp only [fmin,minimum,fadv_eq] at ih ⊢; rw [← ih]

private theorem fnum_eq (r p : ℕ) : fnum r p = numerator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [fnum,numerator,fadv_eq,ih]

private theorem fden_eq (r p : ℕ) : fden r p = denominator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [fden,denominator,fadv_eq,ih]

private theorem fterm_sound {n s p : ℕ} (verified : fterm n s p = true) : Search n s p 0 := by
  simp only [fterm,Bool.or_eq_true] at verified
  rcases verified with arithmetic | common | composite
  · exact terminal_sound (by simp only [terminal,arithmetic,Bool.or_true,Bool.true_or])
  · exact fclose_common common (dvd_refl _) (dvd_refl _)
  · exact terminal_sound (by simp only [terminal,composite,Bool.or_true])

private theorem fsimple_sound {st : State} (verified : fsimple st = true) : st.Closed := by
  cases st with
  | scan n s p r =>
    simp only [fsimple,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,fmin_eq,fnum_eq,fden_eq] at verified
    rcases verified with high | size | ⟨positive,low⟩ | common
    · exact close_high high
    · exact close_size size
    · exact close_low positive low
    · exact fclose_common common (dvd_refl _) (dvd_refl _)
  | power n s p e r =>
    simp only [fsimple,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,fmin_eq,fnum_eq,fden_eq] at verified
    rcases verified with high | ⟨positive,size⟩ | ⟨positive,low⟩ | common
    · exact close_power_high high
    · exact close_power_size positive size
    · exact close_power_low positive low
    · intro a _
      exact fclose_common common (dvd_mul_right _ _) (dvd_mul_right _ _)

/- Skip composites before splitting. The table need not return an actual prime:
it suffices that the next possible prime is at least the returned bound. -/
private theorem advance_search {n s p r : ℕ}
    (after : Search n s (fadv p) (r+1)) : Search n s p (r+1) := by
  intro xs length q e repeated fits
  apply after xs length q e repeated
  cases xs with
  | nil => simp at length
  | cons a xs =>
    rcases a with ⟨t,k⟩
    rw [fadv_eq]
    exact ⟨advance_le fits.1 fits.2.2.1 32, fits.2⟩

private theorem coarse_minimum (p r : ℕ) : p^(r+2) ≤ minimum p (r+1) := by
  induction r generalizing p with
  | zero => exact Nat.pow_le_pow_left (advance_ge p 32) 2
  | succ r ih =>
    have hp := advance_ge p 32
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul hp ((Nat.pow_le_pow_left (hp.trans (Nat.le_succ _)) _).trans (ih _))

/- At the penultimate prime, bound all higher powers by size before
computing the last prime. For this test even q ≥ p + 2 is enough. -/
private def lastPowers (n s p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, a =>
    let x := n*p^a
    let y := s*powerSum p a
    decide (10^21 ≤ x*(p+2)^2) || decide (2*x ≤ y) ||
      (fterm x y (p+2) && lastPowers n s p fuel (a+1))

private theorem lastPowers_sound {n s p fuel a : ℕ} (hp : 0 < p)
    (verified : lastPowers n s p fuel a = true) : Power n s p a 0 := by
  induction fuel generalizing a with
  | zero => simp [lastPowers] at verified
  | succ fuel ih =>
    simp only [lastPowers,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at verified
    rcases verified with (size | high) | branch
    · exact close_power_size hp (size.trans (Nat.mul_le_mul_left _ (coarse_minimum (p+2) 0)))
    · exact close_power_high high
    · exact split_power (fterm_sound branch.1) (ih branch.2)

private def prefixHigh (n s p : ℕ) : Bool := decide (2*n*p ≤ s*(1+p))

/- In the final two slots, q and t are lower bounds for the two remaining
primes. The second is repeated. One table lookup per bound suffices for
both size and abundancy, and nearly always the size bound forces exponent 1. -/
private def pairs (n s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, p =>
    let q := fadv p
    let t := fadv (q+1)
    decide (10^21 ≤ n*(q*t^2)) || decide (s*(q*t) ≤ 2*n*((q-1)*(t-1))) ||
      (decide (Odd q) && pairs n s fuel (q+2) &&
       (if 10^21 ≤ n*q^2*(q+2)^2 then fterm (n*q) (s*(1+q)) (q+2)
        else lastPowers n s q 44 1))

private theorem pairs_sound {n s p fuel : ℕ} (hp : 1 < p)
    (ok : pairs n s fuel p = true) : Search n s p 1 := by
  induction fuel generalizing p with
  | zero => simp [pairs] at ok
  | succ fuel ih =>
    simp only [pairs,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with (size | low) | step
    · apply close_size
      simpa only [minimum,fadv_eq] using size
    · apply close_low hp
      simpa only [numerator,denominator,Nat.mul_one,fadv_eq] using low
    · have hq : 0 < fadv p := by
        rw [fadv_eq]
        exact (Nat.zero_lt_of_lt hp).trans_le (advance_ge p 32)
      apply advance_search
      apply split_prime step.1.1 (ih (by omega) step.1.2)
      intro _
      have h := step.2
      split at h
      · rename_i bound
        apply split_power
        · simpa only [pow_one,powerSum,Nat.zero_add] using fterm_sound h
        · exact close_power_size hq (bound.trans (Nat.mul_le_mul_left _ (coarse_minimum _ 0)))
      · exact lastPowers_sound hq h

private def automatic : ℕ → State → Bool
  | _, .scan n s p 0 => fterm n s p
  | _, .power n s p e 0 => decide (0 < p) && lastPowers n s p 44 e
  | 0, st => fsimple st
  | fuel+1, .power n s p e (r+1) => fsimple (.power n s p e (r+1)) ||
      (automatic fuel (.scan (n*p^e) (s*powerSum p e) (p+2) (r+1)) &&
        automatic fuel (.power n s p (e+1) (r+1)))
  | fuel+1, .scan n s p (r+1) =>
      decide (10^21 ≤ n*p^(r+3)) || fsimple (.scan n s p (r+1)) ||
      if prefixHigh n s p then
        let high := 2*((s/(2*n-s)-1)/2)+1
        decide (Odd high) && prefixHigh n s high && automatic fuel (.scan n s (high+2) (r+1))
      else if r = 0 then decide (1 < p) && pairs n s 1500 p
      else
        let q := fadv p
        decide (Odd q) && automatic fuel (.scan n s (q+2) (r+1)) &&
          automatic fuel (.power n s q 1 r)

theorem automatic_sound {fuel : ℕ} {st : State} (verified : automatic fuel st = true) :
    st.Closed := by
  induction fuel generalizing st with
  | zero =>
    cases st with
    | power n s p e r =>
      cases r with
      | zero =>
        simp only [automatic,Bool.and_eq_true,decide_eq_true_eq] at verified
        exact lastPowers_sound verified.1 verified.2
      | succ r => exact fsimple_sound verified
    | scan n s p r =>
      cases r with
      | zero => exact fterm_sound verified
      | succ r => exact fsimple_sound verified
  | succ fuel ih =>
    cases st with
    | power n s p e r =>
      cases r with
      | zero =>
        simp only [automatic,Bool.and_eq_true,decide_eq_true_eq] at verified
        exact lastPowers_sound verified.1 verified.2
      | succ r =>
        simp only [automatic,Bool.or_eq_true,Bool.and_eq_true] at verified
        rcases verified with simple | branch
        · exact fsimple_sound simple
        · exact split_power (ih branch.1) (ih branch.2)
    | scan n s p r =>
      cases r with
      | zero => exact fterm_sound verified
      | succ r =>
        simp only [automatic,Bool.or_eq_true,decide_eq_true_eq] at verified
        rcases verified with (size | simple) | branch
        · exact close_size (size.trans (Nat.mul_le_mul_left _ (coarse_minimum p (r+1))))
        · exact fsimple_sound simple
        · by_cases upper : prefixHigh n s p = true
          · rw [if_pos upper] at branch
            simp only [Bool.and_eq_true,prefixHigh,decide_eq_true_eq] at branch
            exact split_jump branch.1.1 branch.1.2 (ih branch.2)
          · rw [if_neg upper] at branch
            by_cases last : r = 0
            · subst r
              simp only [if_true,Bool.and_eq_true,decide_eq_true_eq] at branch
              exact pairs_sound branch.1 branch.2
            · simp only [if_neg last,Bool.and_eq_true,decide_eq_true_eq] at branch
              exact advance_search (split_prime branch.1.1 (ih branch.1.2) (fun _ => ih branch.2))

end OddWeirdTinyCase1Arithmetic

open OddWeirdTinyCase1Arithmetic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem length4 : (State.scan 243 364 7 4).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := scan 1701 2912 9 3 (by decide +kernel)
  have h2 := scan 11907 20748 9 3 (by decide +kernel)
  have h3 := scan 83349 145600 9 3 (by decide +kernel)
  have h4 := power 243 364 7 4 3 (by decide +kernel)
  have h5 := split_power (n := 243) (s := 364) (p := 7) (e := 3) (r := 3) h3 h4
  have h6 := split_power (n := 243) (s := 364) (p := 7) (e := 2) (r := 3) h2 h5
  have h7 := split_power (n := 243) (s := 364) (p := 7) (e := 1) (r := 3) h1 h6
  have h8 := scan 243 364 9 4 (by decide +kernel)
  have h9 := split_prime (n := 243) (s := 364) (p := 7) (r := 3) (by decide) h8 (fun _ => h7)
  exact h9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem length5 : (State.scan 243 364 7 5).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := power 1701 2912 11 1 3 (by decide +kernel)
  have h2 := power 1701 2912 13 1 3 (by decide +kernel)
  have h3 := scan 28917 52416 19 3 (by decide +kernel)
  have h4 := power 491589 893984 19 1 2 (by decide +kernel)
  have h5 := scan 491589 893984 21 3 (by decide +kernel)
  have h6 := split_prime (n := 491589) (s := 893984) (p := 19) (r := 2) (by decide) h5 (fun _ => h4)
  have h7 := power 1701 2912 17 3 3 (by decide +kernel)
  have h8 := split_power (n := 1701) (s := 2912) (p := 17) (e := 2) (r := 3) h6 h7
  have h9 := split_power (n := 1701) (s := 2912) (p := 17) (e := 1) (r := 3) h3 h8
  have h10 := scan 1701 2912 19 4 (by decide +kernel)
  have h11 := split_prime (n := 1701) (s := 2912) (p := 17) (r := 3) (by decide) h10 (fun _ => h9)
  have h12 := advance_search (n := 1701) (s := 2912) (p := 15) (r := 3) h11
  have h13 := split_prime (n := 1701) (s := 2912) (p := 13) (r := 3) (by decide) h12 (fun _ => h2)
  have h14 := split_prime (n := 1701) (s := 2912) (p := 11) (r := 3) (by decide) h13 (fun _ => h1)
  have h15 := advance_search (n := 1701) (s := 2912) (p := 9) (r := 3) h14
  have h16 := scan 11907 20748 9 4 (by decide +kernel)
  have h17 := power 83349 145600 11 1 3 (by decide +kernel)
  have h18 := power 83349 145600 13 1 3 (by decide +kernel)
  have h19 := scan 1416933 2620800 19 3 (by decide +kernel)
  have h20 := power 457669359 893984000 43 1 1 (by decide +kernel)
  have h21 := scan 457669359 893984000 45 2 (by decide +kernel)
  have h22 := split_prime (n := 457669359) (s := 893984000) (p := 43) (r := 1) (by decide) h21 (fun _ => h20)
  have h23 := split_jump (n := 457669359) (s := 893984000) (p := 21) (B := 41) (r := 1) (by decide) (by decide) h22
  have h24 := power 24087861 44699200 19 2 2 (by decide +kernel)
  have h25 := split_power (n := 24087861) (s := 44699200) (p := 19) (e := 1) (r := 2) h23 h24
  have h26 := scan 24087861 44699200 21 3 (by decide +kernel)
  have h27 := split_prime (n := 24087861) (s := 44699200) (p := 19) (r := 2) (by decide) h26 (fun _ => h25)
  have h28 := power 83349 145600 17 3 3 (by decide +kernel)
  have h29 := split_power (n := 83349) (s := 145600) (p := 17) (e := 2) (r := 3) h27 h28
  have h30 := split_power (n := 83349) (s := 145600) (p := 17) (e := 1) (r := 3) h19 h29
  have h31 := power 83349 145600 19 1 3 (by decide +kernel)
  have h32 := scan 83349 145600 21 4 (by decide +kernel)
  have h33 := split_prime (n := 83349) (s := 145600) (p := 19) (r := 3) (by decide) h32 (fun _ => h31)
  have h34 := split_prime (n := 83349) (s := 145600) (p := 17) (r := 3) (by decide) h33 (fun _ => h30)
  have h35 := advance_search (n := 83349) (s := 145600) (p := 15) (r := 3) h34
  have h36 := split_prime (n := 83349) (s := 145600) (p := 13) (r := 3) (by decide) h35 (fun _ => h18)
  have h37 := split_prime (n := 83349) (s := 145600) (p := 11) (r := 3) (by decide) h36 (fun _ => h17)
  have h38 := advance_search (n := 83349) (s := 145600) (p := 9) (r := 3) h37
  have h39 := power 583443 1019564 11 1 3 (by decide +kernel)
  have h40 := power 583443 1019564 13 1 3 (by decide +kernel)
  have h41 := scan 9918531 18352152 19 3 (by decide +kernel)
  have h42 := power 168615027 313006148 19 1 2 (by decide +kernel)
  have h43 := scan 168615027 313006148 21 3 (by decide +kernel)
  have h44 := split_prime (n := 168615027) (s := 313006148) (p := 19) (r := 2) (by decide) h43 (fun _ => h42)
  have h45 := power 583443 1019564 17 3 3 (by decide +kernel)
  have h46 := split_power (n := 583443) (s := 1019564) (p := 17) (e := 2) (r := 3) h44 h45
  have h47 := split_power (n := 583443) (s := 1019564) (p := 17) (e := 1) (r := 3) h41 h46
  have h48 := scan 583443 1019564 19 4 (by decide +kernel)
  have h49 := split_prime (n := 583443) (s := 1019564) (p := 17) (r := 3) (by decide) h48 (fun _ => h47)
  have h50 := advance_search (n := 583443) (s := 1019564) (p := 15) (r := 3) h49
  have h51 := split_prime (n := 583443) (s := 1019564) (p := 13) (r := 3) (by decide) h50 (fun _ => h40)
  have h52 := split_prime (n := 583443) (s := 1019564) (p := 11) (r := 3) (by decide) h51 (fun _ => h39)
  have h53 := advance_search (n := 583443) (s := 1019564) (p := 9) (r := 3) h52
  have h54 := scan 4084101 7137312 9 4 (by decide +kernel)
  have h55 := scan 28588707 49961548 9 4 (by decide +kernel)
  have h56 := power 243 364 7 7 4 (by decide +kernel)
  have h57 := split_power (n := 243) (s := 364) (p := 7) (e := 6) (r := 4) h55 h56
  have h58 := split_power (n := 243) (s := 364) (p := 7) (e := 5) (r := 4) h54 h57
  have h59 := split_power (n := 243) (s := 364) (p := 7) (e := 4) (r := 4) h53 h58
  have h60 := split_power (n := 243) (s := 364) (p := 7) (e := 3) (r := 4) h38 h59
  have h61 := split_power (n := 243) (s := 364) (p := 7) (e := 2) (r := 4) h16 h60
  have h62 := split_power (n := 243) (s := 364) (p := 7) (e := 1) (r := 4) h15 h61
  have h63 := scan 243 364 9 5 (by decide +kernel)
  have h64 := split_prime (n := 243) (s := 364) (p := 7) (r := 4) (by decide) h63 (fun _ => h62)
  exact h64

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem length6 : (State.scan 243 364 7 6).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := power 1701 2912 11 1 4 (by decide +kernel)
  have h2 := power 1701 2912 13 1 4 (by decide +kernel)
  have h3 := scan 28917 52416 19 4 (by decide +kernel)
  have h4 := power 9340191 17879680 23 1 2 (by decide +kernel)
  have h5 := scan 270865539 536390400 31 2 (by decide +kernel)
  have h6 := power 7855100631 15573201280 127 1 1 (by decide +kernel)
  have h7 := power 7855100631 15573201280 131 1 1 (by decide +kernel)
  have h8 := power 7855100631 15573201280 137 1 1 (by decide +kernel)
  have h9 := power 7855100631 15573201280 139 1 1 (by decide +kernel)
  have h10 := power 7855100631 15573201280 149 1 1 (by decide +kernel)
  have h11 := power 7855100631 15573201280 151 1 1 (by decide +kernel)
  have h12 := power 7855100631 15573201280 157 1 1 (by decide +kernel)
  have h13 := power 7855100631 15573201280 163 1 1 (by decide +kernel)
  have h14 := scan 7855100631 15573201280 165 2 (by decide +kernel)
  have h15 := split_prime (n := 7855100631) (s := 15573201280) (p := 163) (r := 1) (by decide) h14 (fun _ => h13)
  have h16 := advance_search (n := 7855100631) (s := 15573201280) (p := 159) (r := 1) h15
  have h17 := split_prime (n := 7855100631) (s := 15573201280) (p := 157) (r := 1) (by decide) h16 (fun _ => h12)
  have h18 := advance_search (n := 7855100631) (s := 15573201280) (p := 153) (r := 1) h17
  have h19 := split_prime (n := 7855100631) (s := 15573201280) (p := 151) (r := 1) (by decide) h18 (fun _ => h11)
  have h20 := split_prime (n := 7855100631) (s := 15573201280) (p := 149) (r := 1) (by decide) h19 (fun _ => h10)
  have h21 := advance_search (n := 7855100631) (s := 15573201280) (p := 141) (r := 1) h20
  have h22 := split_prime (n := 7855100631) (s := 15573201280) (p := 139) (r := 1) (by decide) h21 (fun _ => h9)
  have h23 := split_prime (n := 7855100631) (s := 15573201280) (p := 137) (r := 1) (by decide) h22 (fun _ => h8)
  have h24 := advance_search (n := 7855100631) (s := 15573201280) (p := 133) (r := 1) h23
  have h25 := split_prime (n := 7855100631) (s := 15573201280) (p := 131) (r := 1) (by decide) h24 (fun _ => h7)
  have h26 := advance_search (n := 7855100631) (s := 15573201280) (p := 129) (r := 1) h25
  have h27 := split_prime (n := 7855100631) (s := 15573201280) (p := 127) (r := 1) (by decide) h26 (fun _ => h6)
  have h28 := advance_search (n := 7855100631) (s := 15573201280) (p := 115) (r := 1) h27
  have h29 := split_jump (n := 7855100631) (s := 15573201280) (p := 31) (B := 113) (r := 1) (by decide) (by decide) h28
  have h30 := power 9340191 17879680 29 3 2 (by decide +kernel)
  have h31 := split_power (n := 9340191) (s := 17879680) (p := 29) (e := 2) (r := 2) h29 h30
  have h32 := split_power (n := 9340191) (s := 17879680) (p := 29) (e := 1) (r := 2) h5 h31
  have h33 := power 289545921 572149760 83 1 1 (by decide +kernel)
  have h34 := power 289545921 572149760 89 1 1 (by decide +kernel)
  have h35 := power 289545921 572149760 97 1 1 (by decide +kernel)
  have h36 := power 289545921 572149760 101 1 1 (by decide +kernel)
  have h37 := power 289545921 572149760 103 1 1 (by decide +kernel)
  have h38 := power 289545921 572149760 107 1 1 (by decide +kernel)
  have h39 := power 289545921 572149760 109 1 1 (by decide +kernel)
  have h40 := power 289545921 572149760 113 1 1 (by decide +kernel)
  have h41 := scan 289545921 572149760 115 2 (by decide +kernel)
  have h42 := split_prime (n := 289545921) (s := 572149760) (p := 113) (r := 1) (by decide) h41 (fun _ => h40)
  have h43 := advance_search (n := 289545921) (s := 572149760) (p := 111) (r := 1) h42
  have h44 := split_prime (n := 289545921) (s := 572149760) (p := 109) (r := 1) (by decide) h43 (fun _ => h39)
  have h45 := split_prime (n := 289545921) (s := 572149760) (p := 107) (r := 1) (by decide) h44 (fun _ => h38)
  have h46 := advance_search (n := 289545921) (s := 572149760) (p := 105) (r := 1) h45
  have h47 := split_prime (n := 289545921) (s := 572149760) (p := 103) (r := 1) (by decide) h46 (fun _ => h37)
  have h48 := split_prime (n := 289545921) (s := 572149760) (p := 101) (r := 1) (by decide) h47 (fun _ => h36)
  have h49 := advance_search (n := 289545921) (s := 572149760) (p := 99) (r := 1) h48
  have h50 := split_prime (n := 289545921) (s := 572149760) (p := 97) (r := 1) (by decide) h49 (fun _ => h35)
  have h51 := advance_search (n := 289545921) (s := 572149760) (p := 91) (r := 1) h50
  have h52 := split_prime (n := 289545921) (s := 572149760) (p := 89) (r := 1) (by decide) h51 (fun _ => h34)
  have h53 := advance_search (n := 289545921) (s := 572149760) (p := 85) (r := 1) h52
  have h54 := split_prime (n := 289545921) (s := 572149760) (p := 83) (r := 1) (by decide) h53 (fun _ => h33)
  have h55 := split_jump (n := 289545921) (s := 572149760) (p := 33) (B := 81) (r := 1) (by decide) (by decide) h54
  have h56 := power 9340191 17879680 31 2 2 (by decide +kernel)
  have h57 := split_power (n := 9340191) (s := 17879680) (p := 31) (e := 1) (r := 2) h55 h56
  have h58 := power 9340191 17879680 37 1 2 (by decide +kernel)
  have h59 := power 9340191 17879680 41 1 2 (by decide +kernel)
  have h60 := scan 401628213 786705920 45 2 (by decide +kernel)
  have h61 := power 9340191 17879680 43 2 2 (by decide +kernel)
  have h62 := split_power (n := 9340191) (s := 17879680) (p := 43) (e := 1) (r := 2) h60 h61
  have h63 := power 9340191 17879680 47 1 2 (by decide +kernel)
  have h64 := scan 9340191 17879680 49 3 (by decide +kernel)
  have h65 := split_prime (n := 9340191) (s := 17879680) (p := 47) (r := 2) (by decide) h64 (fun _ => h63)
  have h66 := advance_search (n := 9340191) (s := 17879680) (p := 45) (r := 2) h65
  have h67 := split_prime (n := 9340191) (s := 17879680) (p := 43) (r := 2) (by decide) h66 (fun _ => h62)
  have h68 := split_prime (n := 9340191) (s := 17879680) (p := 41) (r := 2) (by decide) h67 (fun _ => h59)
  have h69 := advance_search (n := 9340191) (s := 17879680) (p := 39) (r := 2) h68
  have h70 := split_prime (n := 9340191) (s := 17879680) (p := 37) (r := 2) (by decide) h69 (fun _ => h58)
  have h71 := advance_search (n := 9340191) (s := 17879680) (p := 33) (r := 2) h70
  have h72 := split_prime (n := 9340191) (s := 17879680) (p := 31) (r := 2) (by decide) h71 (fun _ => h57)
  have h73 := split_prime (n := 9340191) (s := 17879680) (p := 29) (r := 2) (by decide) h72 (fun _ => h32)
  have h74 := advance_search (n := 9340191) (s := 17879680) (p := 25) (r := 2) h73
  have h75 := split_prime (n := 9340191) (s := 17879680) (p := 23) (r := 2) (by decide) h74 (fun _ => h4)
  have h76 := split_jump (n := 9340191) (s := 17879680) (p := 21) (B := 21) (r := 2) (by decide) (by decide) h75
  have h77 := scan 177463629 340607904 21 3 (by decide +kernel)
  have h78 := power 3371808951 6472444160 29 1 2 (by decide +kernel)
  have h79 := power 3371808951 6472444160 31 1 2 (by decide +kernel)
  have h80 := scan 3371808951 6472444160 33 3 (by decide +kernel)
  have h81 := split_prime (n := 3371808951) (s := 6472444160) (p := 31) (r := 2) (by decide) h80 (fun _ => h79)
  have h82 := split_prime (n := 3371808951) (s := 6472444160) (p := 29) (r := 2) (by decide) h81 (fun _ => h78)
  have h83 := advance_search (n := 3371808951) (s := 6472444160) (p := 25) (r := 2) h82
  have h84 := split_jump (n := 3371808951) (s := 6472444160) (p := 21) (B := 23) (r := 2) (by decide) (by decide) h83
  have h85 := power 491589 893984 19 4 3 (by decide +kernel)
  have h86 := split_power (n := 491589) (s := 893984) (p := 19) (e := 3) (r := 3) h84 h85
  have h87 := split_power (n := 491589) (s := 893984) (p := 19) (e := 2) (r := 3) h77 h86
  have h88 := split_power (n := 491589) (s := 893984) (p := 19) (e := 1) (r := 3) h76 h87
  have h89 := scan 11306547 21455616 25 3 (by decide +kernel)
  have h90 := power 260050581 494373152 29 1 2 (by decide +kernel)
  have h91 := power 260050581 494373152 31 1 2 (by decide +kernel)
  have h92 := power 260050581 494373152 37 1 2 (by decide +kernel)
  have h93 := scan 260050581 494373152 39 3 (by decide +kernel)
  have h94 := split_prime (n := 260050581) (s := 494373152) (p := 37) (r := 2) (by decide) h93 (fun _ => h92)
  have h95 := advance_search (n := 260050581) (s := 494373152) (p := 33) (r := 2) h94
  have h96 := split_prime (n := 260050581) (s := 494373152) (p := 31) (r := 2) (by decide) h95 (fun _ => h91)
  have h97 := split_prime (n := 260050581) (s := 494373152) (p := 29) (r := 2) (by decide) h96 (fun _ => h90)
  have h98 := advance_search (n := 260050581) (s := 494373152) (p := 25) (r := 2) h97
  have h99 := power 491589 893984 23 3 3 (by decide +kernel)
  have h100 := split_power (n := 491589) (s := 893984) (p := 23) (e := 2) (r := 3) h98 h99
  have h101 := split_power (n := 491589) (s := 893984) (p := 23) (e := 1) (r := 3) h89 h100
  have h102 := scan 14256081 26819520 31 3 (by decide +kernel)
  have h103 := power 413426349 778660064 31 1 2 (by decide +kernel)
  have h104 := scan 413426349 778660064 33 3 (by decide +kernel)
  have h105 := split_prime (n := 413426349) (s := 778660064) (p := 31) (r := 2) (by decide) h104 (fun _ => h103)
  have h106 := power 491589 893984 29 3 3 (by decide +kernel)
  have h107 := split_power (n := 491589) (s := 893984) (p := 29) (e := 2) (r := 3) h105 h106
  have h108 := split_power (n := 491589) (s := 893984) (p := 29) (e := 1) (r := 3) h102 h107
  have h109 := scan 491589 893984 31 4 (by decide +kernel)
  have h110 := split_prime (n := 491589) (s := 893984) (p := 29) (r := 3) (by decide) h109 (fun _ => h108)
  have h111 := advance_search (n := 491589) (s := 893984) (p := 25) (r := 3) h110
  have h112 := split_prime (n := 491589) (s := 893984) (p := 23) (r := 3) (by decide) h111 (fun _ => h101)
  have h113 := advance_search (n := 491589) (s := 893984) (p := 21) (r := 3) h112
  have h114 := split_prime (n := 491589) (s := 893984) (p := 19) (r := 3) (by decide) h113 (fun _ => h88)
  have h115 := scan 8357013 15200640 19 4 (by decide +kernel)
  have h116 := power 2699315199 5168275840 23 1 2 (by decide +kernel)
  have h117 := power 2699315199 5168275840 29 1 2 (by decide +kernel)
  have h118 := power 2699315199 5168275840 31 1 2 (by decide +kernel)
  have h119 := scan 2699315199 5168275840 33 3 (by decide +kernel)
  have h120 := split_prime (n := 2699315199) (s := 5168275840) (p := 31) (r := 2) (by decide) h119 (fun _ => h118)
  have h121 := split_prime (n := 2699315199) (s := 5168275840) (p := 29) (r := 2) (by decide) h120 (fun _ => h117)
  have h122 := advance_search (n := 2699315199) (s := 5168275840) (p := 25) (r := 2) h121
  have h123 := split_prime (n := 2699315199) (s := 5168275840) (p := 23) (r := 2) (by decide) h122 (fun _ => h116)
  have h124 := split_jump (n := 2699315199) (s := 5168275840) (p := 21) (B := 21) (r := 2) (by decide) (by decide) h123
  have h125 := power 142069221 258413792 19 2 3 (by decide +kernel)
  have h126 := split_power (n := 142069221) (s := 258413792) (p := 19) (e := 1) (r := 3) h124 h125
  have h127 := scan 142069221 258413792 21 4 (by decide +kernel)
  have h128 := split_prime (n := 142069221) (s := 258413792) (p := 19) (r := 3) (by decide) h127 (fun _ => h126)
  have h129 := power 1701 2912 17 5 4 (by decide +kernel)
  have h130 := split_power (n := 1701) (s := 2912) (p := 17) (e := 4) (r := 4) h128 h129
  have h131 := split_power (n := 1701) (s := 2912) (p := 17) (e := 3) (r := 4) h115 h130
  have h132 := split_power (n := 1701) (s := 2912) (p := 17) (e := 2) (r := 4) h114 h131
  have h133 := split_power (n := 1701) (s := 2912) (p := 17) (e := 1) (r := 4) h3 h132
  have h134 := scan 743337 1397760 25 3 (by decide +kernel)
  have h135 := power 17096751 32206720 29 1 2 (by decide +kernel)
  have h136 := power 17096751 32206720 31 1 2 (by decide +kernel)
  have h137 := scan 17096751 32206720 33 3 (by decide +kernel)
  have h138 := split_prime (n := 17096751) (s := 32206720) (p := 31) (r := 2) (by decide) h137 (fun _ => h136)
  have h139 := split_prime (n := 17096751) (s := 32206720) (p := 29) (r := 2) (by decide) h138 (fun _ => h135)
  have h140 := advance_search (n := 17096751) (s := 32206720) (p := 25) (r := 2) h139
  have h141 := power 32319 58240 23 3 3 (by decide +kernel)
  have h142 := split_power (n := 32319) (s := 58240) (p := 23) (e := 2) (r := 3) h140 h141
  have h143 := split_power (n := 32319) (s := 58240) (p := 23) (e := 1) (r := 3) h134 h142
  have h144 := scan 32319 58240 25 4 (by decide +kernel)
  have h145 := split_prime (n := 32319) (s := 58240) (p := 23) (r := 3) (by decide) h144 (fun _ => h143)
  have h146 := advance_search (n := 32319) (s := 58240) (p := 21) (r := 3) h145
  have h147 := scan 614061 1109472 21 4 (by decide +kernel)
  have h148 := scan 11667159 21082880 21 4 (by decide +kernel)
  have h149 := power 1701 2912 19 4 4 (by decide +kernel)
  have h150 := split_power (n := 1701) (s := 2912) (p := 19) (e := 3) (r := 4) h148 h149
  have h151 := split_power (n := 1701) (s := 2912) (p := 19) (e := 2) (r := 4) h147 h150
  have h152 := split_power (n := 1701) (s := 2912) (p := 19) (e := 1) (r := 4) h146 h151
  have h153 := scan 1701 2912 21 5 (by decide +kernel)
  have h154 := split_prime (n := 1701) (s := 2912) (p := 19) (r := 4) (by decide) h153 (fun _ => h152)
  have h155 := split_prime (n := 1701) (s := 2912) (p := 17) (r := 4) (by decide) h154 (fun _ => h133)
  have h156 := advance_search (n := 1701) (s := 2912) (p := 15) (r := 4) h155
  have h157 := split_prime (n := 1701) (s := 2912) (p := 13) (r := 4) (by decide) h156 (fun _ => h2)
  have h158 := split_prime (n := 1701) (s := 2912) (p := 11) (r := 4) (by decide) h157 (fun _ => h1)
  have h159 := advance_search (n := 1701) (s := 2912) (p := 9) (r := 4) h158
  have h160 := scan 11907 20748 9 5 (by decide +kernel)
  have h161 := power 83349 145600 11 1 4 (by decide +kernel)
  have h162 := power 83349 145600 13 1 4 (by decide +kernel)
  have h163 := scan 1416933 2620800 19 4 (by decide +kernel)
  have h164 := power 457669359 893984000 43 1 2 (by decide +kernel)
  have h165 := power 457669359 893984000 47 1 2 (by decide +kernel)
  have h166 := power 457669359 893984000 53 1 2 (by decide +kernel)
  have h167 := power 457669359 893984000 59 1 2 (by decide +kernel)
  have h168 := power 457669359 893984000 61 1 2 (by decide +kernel)
  have h169 := power 457669359 893984000 67 1 2 (by decide +kernel)
  have h170 := power 457669359 893984000 71 1 2 (by decide +kernel)
  have h171 := power 457669359 893984000 73 1 2 (by decide +kernel)
  have h172 := power 457669359 893984000 79 1 2 (by decide +kernel)
  have h173 := scan 457669359 893984000 81 3 (by decide +kernel)
  have h174 := split_prime (n := 457669359) (s := 893984000) (p := 79) (r := 2) (by decide) h173 (fun _ => h172)
  have h175 := advance_search (n := 457669359) (s := 893984000) (p := 75) (r := 2) h174
  have h176 := split_prime (n := 457669359) (s := 893984000) (p := 73) (r := 2) (by decide) h175 (fun _ => h171)
  have h177 := split_prime (n := 457669359) (s := 893984000) (p := 71) (r := 2) (by decide) h176 (fun _ => h170)
  have h178 := advance_search (n := 457669359) (s := 893984000) (p := 69) (r := 2) h177
  have h179 := split_prime (n := 457669359) (s := 893984000) (p := 67) (r := 2) (by decide) h178 (fun _ => h169)
  have h180 := advance_search (n := 457669359) (s := 893984000) (p := 63) (r := 2) h179
  have h181 := split_prime (n := 457669359) (s := 893984000) (p := 61) (r := 2) (by decide) h180 (fun _ => h168)
  have h182 := split_prime (n := 457669359) (s := 893984000) (p := 59) (r := 2) (by decide) h181 (fun _ => h167)
  have h183 := advance_search (n := 457669359) (s := 893984000) (p := 55) (r := 2) h182
  have h184 := split_prime (n := 457669359) (s := 893984000) (p := 53) (r := 2) (by decide) h183 (fun _ => h166)
  have h185 := advance_search (n := 457669359) (s := 893984000) (p := 49) (r := 2) h184
  have h186 := split_prime (n := 457669359) (s := 893984000) (p := 47) (r := 2) (by decide) h185 (fun _ => h165)
  have h187 := advance_search (n := 457669359) (s := 893984000) (p := 45) (r := 2) h186
  have h188 := split_prime (n := 457669359) (s := 893984000) (p := 43) (r := 2) (by decide) h187 (fun _ => h164)
  have h189 := split_jump (n := 457669359) (s := 893984000) (p := 21) (B := 41) (r := 2) (by decide) (by decide) h188
  have h190 := power 24087861 44699200 19 2 3 (by decide +kernel)
  have h191 := split_power (n := 24087861) (s := 44699200) (p := 19) (e := 1) (r := 3) h189 h190
  have h192 := power 24087861 44699200 23 1 3 (by decide +kernel)
  have h193 := power 24087861 44699200 29 1 3 (by decide +kernel)
  have h194 := power 746723691 1430374400 37 1 2 (by decide +kernel)
  have h195 := scan 746723691 1430374400 39 3 (by decide +kernel)
  have h196 := split_prime (n := 746723691) (s := 1430374400) (p := 37) (r := 2) (by decide) h195 (fun _ => h194)
  have h197 := advance_search (n := 746723691) (s := 1430374400) (p := 33) (r := 2) h196
  have h198 := power 24087861 44699200 31 2 3 (by decide +kernel)
  have h199 := split_power (n := 24087861) (s := 44699200) (p := 31) (e := 1) (r := 3) h197 h198
  have h200 := scan 24087861 44699200 33 4 (by decide +kernel)
  have h201 := split_prime (n := 24087861) (s := 44699200) (p := 31) (r := 3) (by decide) h200 (fun _ => h199)
  have h202 := split_prime (n := 24087861) (s := 44699200) (p := 29) (r := 3) (by decide) h201 (fun _ => h193)
  have h203 := advance_search (n := 24087861) (s := 44699200) (p := 25) (r := 3) h202
  have h204 := split_prime (n := 24087861) (s := 44699200) (p := 23) (r := 3) (by decide) h203 (fun _ => h192)
  have h205 := advance_search (n := 24087861) (s := 44699200) (p := 21) (r := 3) h204
  have h206 := split_prime (n := 24087861) (s := 44699200) (p := 19) (r := 3) (by decide) h205 (fun _ => h191)
  have h207 := power 83349 145600 17 3 4 (by decide +kernel)
  have h208 := split_power (n := 83349) (s := 145600) (p := 17) (e := 2) (r := 4) h206 h207
  have h209 := split_power (n := 83349) (s := 145600) (p := 17) (e := 1) (r := 4) h163 h208
  have h210 := power 1583631 2912000 23 1 3 (by decide +kernel)
  have h211 := power 1583631 2912000 29 1 3 (by decide +kernel)
  have h212 := power 1583631 2912000 31 1 3 (by decide +kernel)
  have h213 := scan 1583631 2912000 33 4 (by decide +kernel)
  have h214 := split_prime (n := 1583631) (s := 2912000) (p := 31) (r := 3) (by decide) h213 (fun _ => h212)
  have h215 := split_prime (n := 1583631) (s := 2912000) (p := 29) (r := 3) (by decide) h214 (fun _ => h211)
  have h216 := advance_search (n := 1583631) (s := 2912000) (p := 25) (r := 3) h215
  have h217 := split_prime (n := 1583631) (s := 2912000) (p := 23) (r := 3) (by decide) h216 (fun _ => h210)
  have h218 := advance_search (n := 1583631) (s := 2912000) (p := 21) (r := 3) h217
  have h219 := power 83349 145600 19 2 4 (by decide +kernel)
  have h220 := split_power (n := 83349) (s := 145600) (p := 19) (e := 1) (r := 4) h218 h219
  have h221 := scan 83349 145600 21 5 (by decide +kernel)
  have h222 := split_prime (n := 83349) (s := 145600) (p := 19) (r := 4) (by decide) h221 (fun _ => h220)
  have h223 := split_prime (n := 83349) (s := 145600) (p := 17) (r := 4) (by decide) h222 (fun _ => h209)
  have h224 := advance_search (n := 83349) (s := 145600) (p := 15) (r := 4) h223
  have h225 := split_prime (n := 83349) (s := 145600) (p := 13) (r := 4) (by decide) h224 (fun _ => h162)
  have h226 := split_prime (n := 83349) (s := 145600) (p := 11) (r := 4) (by decide) h225 (fun _ => h161)
  have h227 := advance_search (n := 83349) (s := 145600) (p := 9) (r := 4) h226
  have h228 := power 583443 1019564 11 1 4 (by decide +kernel)
  have h229 := power 583443 1019564 13 1 4 (by decide +kernel)
  have h230 := scan 9918531 18352152 19 4 (by decide +kernel)
  have h231 := power 168615027 313006148 19 1 3 (by decide +kernel)
  have h232 := power 168615027 313006148 23 1 3 (by decide +kernel)
  have h233 := power 168615027 313006148 29 1 3 (by decide +kernel)
  have h234 := scan 168615027 313006148 31 4 (by decide +kernel)
  have h235 := split_prime (n := 168615027) (s := 313006148) (p := 29) (r := 3) (by decide) h234 (fun _ => h233)
  have h236 := advance_search (n := 168615027) (s := 313006148) (p := 25) (r := 3) h235
  have h237 := split_prime (n := 168615027) (s := 313006148) (p := 23) (r := 3) (by decide) h236 (fun _ => h232)
  have h238 := advance_search (n := 168615027) (s := 313006148) (p := 21) (r := 3) h237
  have h239 := split_prime (n := 168615027) (s := 313006148) (p := 19) (r := 3) (by decide) h238 (fun _ => h231)
  have h240 := power 583443 1019564 17 3 4 (by decide +kernel)
  have h241 := split_power (n := 583443) (s := 1019564) (p := 17) (e := 2) (r := 4) h239 h240
  have h242 := split_power (n := 583443) (s := 1019564) (p := 17) (e := 1) (r := 4) h230 h241
  have h243 := power 11085417 20391280 23 1 3 (by decide +kernel)
  have h244 := power 11085417 20391280 29 1 3 (by decide +kernel)
  have h245 := scan 11085417 20391280 31 4 (by decide +kernel)
  have h246 := split_prime (n := 11085417) (s := 20391280) (p := 29) (r := 3) (by decide) h245 (fun _ => h244)
  have h247 := advance_search (n := 11085417) (s := 20391280) (p := 25) (r := 3) h246
  have h248 := split_prime (n := 11085417) (s := 20391280) (p := 23) (r := 3) (by decide) h247 (fun _ => h243)
  have h249 := advance_search (n := 11085417) (s := 20391280) (p := 21) (r := 3) h248
  have h250 := power 583443 1019564 19 2 4 (by decide +kernel)
  have h251 := split_power (n := 583443) (s := 1019564) (p := 19) (e := 1) (r := 4) h249 h250
  have h252 := scan 583443 1019564 21 5 (by decide +kernel)
  have h253 := split_prime (n := 583443) (s := 1019564) (p := 19) (r := 4) (by decide) h252 (fun _ => h251)
  have h254 := split_prime (n := 583443) (s := 1019564) (p := 17) (r := 4) (by decide) h253 (fun _ => h242)
  have h255 := advance_search (n := 583443) (s := 1019564) (p := 15) (r := 4) h254
  have h256 := split_prime (n := 583443) (s := 1019564) (p := 13) (r := 4) (by decide) h255 (fun _ => h229)
  have h257 := split_prime (n := 583443) (s := 1019564) (p := 11) (r := 4) (by decide) h256 (fun _ => h228)
  have h258 := advance_search (n := 583443) (s := 1019564) (p := 9) (r := 4) h257
  have h259 := power 243 364 7 5 5 (by decide +kernel)
  have h260 := split_power (n := 243) (s := 364) (p := 7) (e := 4) (r := 5) h258 h259
  have h261 := split_power (n := 243) (s := 364) (p := 7) (e := 3) (r := 5) h227 h260
  have h262 := split_power (n := 243) (s := 364) (p := 7) (e := 2) (r := 5) h160 h261
  have h263 := split_power (n := 243) (s := 364) (p := 7) (e := 1) (r := 5) h159 h262
  have h264 := power 2673 4368 13 1 4 (by decide +kernel)
  have h265 := power 2673 4368 17 1 4 (by decide +kernel)
  have h266 := scan 2673 4368 19 5 (by decide +kernel)
  have h267 := split_prime (n := 2673) (s := 4368) (p := 17) (r := 4) (by decide) h266 (fun _ => h265)
  have h268 := advance_search (n := 2673) (s := 4368) (p := 15) (r := 4) h267
  have h269 := split_prime (n := 2673) (s := 4368) (p := 13) (r := 4) (by decide) h268 (fun _ => h264)
  have h270 := scan 29403 48412 13 5 (by decide +kernel)
  have h271 := scan 323433 532896 13 5 (by decide +kernel)
  have h272 := power 3557763 5862220 13 1 4 (by decide +kernel)
  have h273 := power 3557763 5862220 17 1 4 (by decide +kernel)
  have h274 := scan 3557763 5862220 19 5 (by decide +kernel)
  have h275 := split_prime (n := 3557763) (s := 5862220) (p := 17) (r := 4) (by decide) h274 (fun _ => h273)
  have h276 := advance_search (n := 3557763) (s := 5862220) (p := 15) (r := 4) h275
  have h277 := split_prime (n := 3557763) (s := 5862220) (p := 13) (r := 4) (by decide) h276 (fun _ => h272)
  have h278 := power 243 364 11 5 5 (by decide +kernel)
  have h279 := split_power (n := 243) (s := 364) (p := 11) (e := 4) (r := 5) h277 h278
  have h280 := split_power (n := 243) (s := 364) (p := 11) (e := 3) (r := 5) h271 h279
  have h281 := split_power (n := 243) (s := 364) (p := 11) (e := 2) (r := 5) h270 h280
  have h282 := split_power (n := 243) (s := 364) (p := 11) (e := 1) (r := 5) h269 h281
  have h283 := scan 243 364 13 6 (by decide +kernel)
  have h284 := split_prime (n := 243) (s := 364) (p := 11) (r := 5) (by decide) h283 (fun _ => h282)
  have h285 := advance_search (n := 243) (s := 364) (p := 9) (r := 5) h284
  have h286 := split_prime (n := 243) (s := 364) (p := 7) (r := 5) (by decide) h285 (fun _ => h263)
  exact h286

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem length7 : (State.scan 243 364 7 7).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := power 1701 2912 11 1 5 (by decide +kernel)
  have h2 := power 1701 2912 13 1 5 (by decide +kernel)
  have h3 := scan 28917 52416 19 5 (by decide +kernel)
  have h4 := power 9340191 17879680 23 1 3 (by decide +kernel)
  have h5 := power 9340191 17879680 29 1 3 (by decide +kernel)
  have h6 := power 289545921 572149760 83 1 2 (by decide +kernel)
  have h7 := power 289545921 572149760 89 1 2 (by decide +kernel)
  have h8 := power 289545921 572149760 97 1 2 (by decide +kernel)
  have h9 := power 289545921 572149760 101 1 2 (by decide +kernel)
  have h10 := power 289545921 572149760 103 1 2 (by decide +kernel)
  have h11 := power 289545921 572149760 107 1 2 (by decide +kernel)
  have h12 := power 289545921 572149760 109 1 2 (by decide +kernel)
  have h13 := power 289545921 572149760 113 1 2 (by decide +kernel)
  have h14 := power 289545921 572149760 127 1 2 (by decide +kernel)
  have h15 := power 289545921 572149760 131 1 2 (by decide +kernel)
  have h16 := power 289545921 572149760 137 1 2 (by decide +kernel)
  have h17 := power 289545921 572149760 139 1 2 (by decide +kernel)
  have h18 := power 289545921 572149760 149 1 2 (by decide +kernel)
  have h19 := power 289545921 572149760 151 1 2 (by decide +kernel)
  have h20 := power 289545921 572149760 157 1 2 (by decide +kernel)
  have h21 := power 289545921 572149760 163 1 2 (by decide +kernel)
  have h22 := power 289545921 572149760 167 1 2 (by decide +kernel)
  have h23 := power 289545921 572149760 173 1 2 (by decide +kernel)
  have h24 := power 289545921 572149760 179 1 2 (by decide +kernel)
  have h25 := power 289545921 572149760 181 1 2 (by decide +kernel)
  have h26 := power 289545921 572149760 191 1 2 (by decide +kernel)
  have h27 := power 289545921 572149760 193 1 2 (by decide +kernel)
  have h28 := power 289545921 572149760 197 1 2 (by decide +kernel)
  have h29 := power 289545921 572149760 199 1 2 (by decide +kernel)
  have h30 := scan 289545921 572149760 201 3 (by decide +kernel)
  have h31 := split_prime (n := 289545921) (s := 572149760) (p := 199) (r := 2) (by decide) h30 (fun _ => h29)
  have h32 := split_prime (n := 289545921) (s := 572149760) (p := 197) (r := 2) (by decide) h31 (fun _ => h28)
  have h33 := advance_search (n := 289545921) (s := 572149760) (p := 195) (r := 2) h32
  have h34 := split_prime (n := 289545921) (s := 572149760) (p := 193) (r := 2) (by decide) h33 (fun _ => h27)
  have h35 := split_prime (n := 289545921) (s := 572149760) (p := 191) (r := 2) (by decide) h34 (fun _ => h26)
  have h36 := advance_search (n := 289545921) (s := 572149760) (p := 183) (r := 2) h35
  have h37 := split_prime (n := 289545921) (s := 572149760) (p := 181) (r := 2) (by decide) h36 (fun _ => h25)
  have h38 := split_prime (n := 289545921) (s := 572149760) (p := 179) (r := 2) (by decide) h37 (fun _ => h24)
  have h39 := advance_search (n := 289545921) (s := 572149760) (p := 175) (r := 2) h38
  have h40 := split_prime (n := 289545921) (s := 572149760) (p := 173) (r := 2) (by decide) h39 (fun _ => h23)
  have h41 := advance_search (n := 289545921) (s := 572149760) (p := 169) (r := 2) h40
  have h42 := split_prime (n := 289545921) (s := 572149760) (p := 167) (r := 2) (by decide) h41 (fun _ => h22)
  have h43 := advance_search (n := 289545921) (s := 572149760) (p := 165) (r := 2) h42
  have h44 := split_prime (n := 289545921) (s := 572149760) (p := 163) (r := 2) (by decide) h43 (fun _ => h21)
  have h45 := advance_search (n := 289545921) (s := 572149760) (p := 159) (r := 2) h44
  have h46 := split_prime (n := 289545921) (s := 572149760) (p := 157) (r := 2) (by decide) h45 (fun _ => h20)
  have h47 := advance_search (n := 289545921) (s := 572149760) (p := 153) (r := 2) h46
  have h48 := split_prime (n := 289545921) (s := 572149760) (p := 151) (r := 2) (by decide) h47 (fun _ => h19)
  have h49 := split_prime (n := 289545921) (s := 572149760) (p := 149) (r := 2) (by decide) h48 (fun _ => h18)
  have h50 := advance_search (n := 289545921) (s := 572149760) (p := 141) (r := 2) h49
  have h51 := split_prime (n := 289545921) (s := 572149760) (p := 139) (r := 2) (by decide) h50 (fun _ => h17)
  have h52 := split_prime (n := 289545921) (s := 572149760) (p := 137) (r := 2) (by decide) h51 (fun _ => h16)
  have h53 := advance_search (n := 289545921) (s := 572149760) (p := 133) (r := 2) h52
  have h54 := split_prime (n := 289545921) (s := 572149760) (p := 131) (r := 2) (by decide) h53 (fun _ => h15)
  have h55 := advance_search (n := 289545921) (s := 572149760) (p := 129) (r := 2) h54
  have h56 := split_prime (n := 289545921) (s := 572149760) (p := 127) (r := 2) (by decide) h55 (fun _ => h14)
  have h57 := advance_search (n := 289545921) (s := 572149760) (p := 115) (r := 2) h56
  have h58 := split_prime (n := 289545921) (s := 572149760) (p := 113) (r := 2) (by decide) h57 (fun _ => h13)
  have h59 := advance_search (n := 289545921) (s := 572149760) (p := 111) (r := 2) h58
  have h60 := split_prime (n := 289545921) (s := 572149760) (p := 109) (r := 2) (by decide) h59 (fun _ => h12)
  have h61 := split_prime (n := 289545921) (s := 572149760) (p := 107) (r := 2) (by decide) h60 (fun _ => h11)
  have h62 := advance_search (n := 289545921) (s := 572149760) (p := 105) (r := 2) h61
  have h63 := split_prime (n := 289545921) (s := 572149760) (p := 103) (r := 2) (by decide) h62 (fun _ => h10)
  have h64 := split_prime (n := 289545921) (s := 572149760) (p := 101) (r := 2) (by decide) h63 (fun _ => h9)
  have h65 := advance_search (n := 289545921) (s := 572149760) (p := 99) (r := 2) h64
  have h66 := split_prime (n := 289545921) (s := 572149760) (p := 97) (r := 2) (by decide) h65 (fun _ => h8)
  have h67 := advance_search (n := 289545921) (s := 572149760) (p := 91) (r := 2) h66
  have h68 := split_prime (n := 289545921) (s := 572149760) (p := 89) (r := 2) (by decide) h67 (fun _ => h7)
  have h69 := advance_search (n := 289545921) (s := 572149760) (p := 85) (r := 2) h68
  have h70 := split_prime (n := 289545921) (s := 572149760) (p := 83) (r := 2) (by decide) h69 (fun _ => h6)
  have h71 := split_jump (n := 289545921) (s := 572149760) (p := 33) (B := 81) (r := 2) (by decide) (by decide) h70
  have h72 := power 9340191 17879680 31 2 3 (by decide +kernel)
  have h73 := split_power (n := 9340191) (s := 17879680) (p := 31) (e := 1) (r := 3) h71 h72
  have h74 := power 9340191 17879680 37 1 3 (by decide +kernel)
  have h75 := power 9340191 17879680 41 1 3 (by decide +kernel)
  have h76 := power 401628213 786705920 53 1 2 (by decide +kernel)
  have h77 := power 401628213 786705920 59 1 2 (by decide +kernel)
  have h78 := power 401628213 786705920 61 1 2 (by decide +kernel)
  have h79 := power 401628213 786705920 67 1 2 (by decide +kernel)
  have h80 := power 401628213 786705920 71 1 2 (by decide +kernel)
  have h81 := power 401628213 786705920 73 1 2 (by decide +kernel)
  have h82 := power 401628213 786705920 79 1 2 (by decide +kernel)
  have h83 := power 401628213 786705920 83 1 2 (by decide +kernel)
  have h84 := power 401628213 786705920 89 1 2 (by decide +kernel)
  have h85 := power 401628213 786705920 97 1 2 (by decide +kernel)
  have h86 := power 401628213 786705920 101 1 2 (by decide +kernel)
  have h87 := power 401628213 786705920 103 1 2 (by decide +kernel)
  have h88 := power 401628213 786705920 107 1 2 (by decide +kernel)
  have h89 := power 401628213 786705920 109 1 2 (by decide +kernel)
  have h90 := scan 401628213 786705920 111 3 (by decide +kernel)
  have h91 := split_prime (n := 401628213) (s := 786705920) (p := 109) (r := 2) (by decide) h90 (fun _ => h89)
  have h92 := split_prime (n := 401628213) (s := 786705920) (p := 107) (r := 2) (by decide) h91 (fun _ => h88)
  have h93 := advance_search (n := 401628213) (s := 786705920) (p := 105) (r := 2) h92
  have h94 := split_prime (n := 401628213) (s := 786705920) (p := 103) (r := 2) (by decide) h93 (fun _ => h87)
  have h95 := split_prime (n := 401628213) (s := 786705920) (p := 101) (r := 2) (by decide) h94 (fun _ => h86)
  have h96 := advance_search (n := 401628213) (s := 786705920) (p := 99) (r := 2) h95
  have h97 := split_prime (n := 401628213) (s := 786705920) (p := 97) (r := 2) (by decide) h96 (fun _ => h85)
  have h98 := advance_search (n := 401628213) (s := 786705920) (p := 91) (r := 2) h97
  have h99 := split_prime (n := 401628213) (s := 786705920) (p := 89) (r := 2) (by decide) h98 (fun _ => h84)
  have h100 := advance_search (n := 401628213) (s := 786705920) (p := 85) (r := 2) h99
  have h101 := split_prime (n := 401628213) (s := 786705920) (p := 83) (r := 2) (by decide) h100 (fun _ => h83)
  have h102 := advance_search (n := 401628213) (s := 786705920) (p := 81) (r := 2) h101
  have h103 := split_prime (n := 401628213) (s := 786705920) (p := 79) (r := 2) (by decide) h102 (fun _ => h82)
  have h104 := advance_search (n := 401628213) (s := 786705920) (p := 75) (r := 2) h103
  have h105 := split_prime (n := 401628213) (s := 786705920) (p := 73) (r := 2) (by decide) h104 (fun _ => h81)
  have h106 := split_prime (n := 401628213) (s := 786705920) (p := 71) (r := 2) (by decide) h105 (fun _ => h80)
  have h107 := advance_search (n := 401628213) (s := 786705920) (p := 69) (r := 2) h106
  have h108 := split_prime (n := 401628213) (s := 786705920) (p := 67) (r := 2) (by decide) h107 (fun _ => h79)
  have h109 := advance_search (n := 401628213) (s := 786705920) (p := 63) (r := 2) h108
  have h110 := split_prime (n := 401628213) (s := 786705920) (p := 61) (r := 2) (by decide) h109 (fun _ => h78)
  have h111 := split_prime (n := 401628213) (s := 786705920) (p := 59) (r := 2) (by decide) h110 (fun _ => h77)
  have h112 := advance_search (n := 401628213) (s := 786705920) (p := 55) (r := 2) h111
  have h113 := split_prime (n := 401628213) (s := 786705920) (p := 53) (r := 2) (by decide) h112 (fun _ => h76)
  have h114 := advance_search (n := 401628213) (s := 786705920) (p := 49) (r := 2) h113
  have h115 := split_jump (n := 401628213) (s := 786705920) (p := 45) (B := 47) (r := 2) (by decide) (by decide) h114
  have h116 := power 9340191 17879680 43 2 3 (by decide +kernel)
  have h117 := split_power (n := 9340191) (s := 17879680) (p := 43) (e := 1) (r := 3) h115 h116
  have h118 := power 9340191 17879680 47 1 3 (by decide +kernel)
  have h119 := power 9340191 17879680 53 1 3 (by decide +kernel)
  have h120 := power 9340191 17879680 59 1 3 (by decide +kernel)
  have h121 := power 569751651 1108540160 67 1 2 (by decide +kernel)
  have h122 := power 569751651 1108540160 71 1 2 (by decide +kernel)
  have h123 := power 569751651 1108540160 73 1 2 (by decide +kernel)
  have h124 := scan 569751651 1108540160 75 3 (by decide +kernel)
  have h125 := split_prime (n := 569751651) (s := 1108540160) (p := 73) (r := 2) (by decide) h124 (fun _ => h123)
  have h126 := split_prime (n := 569751651) (s := 1108540160) (p := 71) (r := 2) (by decide) h125 (fun _ => h122)
  have h127 := advance_search (n := 569751651) (s := 1108540160) (p := 69) (r := 2) h126
  have h128 := split_prime (n := 569751651) (s := 1108540160) (p := 67) (r := 2) (by decide) h127 (fun _ => h121)
  have h129 := advance_search (n := 569751651) (s := 1108540160) (p := 63) (r := 2) h128
  have h130 := power 9340191 17879680 61 2 3 (by decide +kernel)
  have h131 := split_power (n := 9340191) (s := 17879680) (p := 61) (e := 1) (r := 3) h129 h130
  have h132 := scan 9340191 17879680 63 4 (by decide +kernel)
  have h133 := split_prime (n := 9340191) (s := 17879680) (p := 61) (r := 3) (by decide) h132 (fun _ => h131)
  have h134 := split_prime (n := 9340191) (s := 17879680) (p := 59) (r := 3) (by decide) h133 (fun _ => h120)
  have h135 := advance_search (n := 9340191) (s := 17879680) (p := 55) (r := 3) h134
  have h136 := split_prime (n := 9340191) (s := 17879680) (p := 53) (r := 3) (by decide) h135 (fun _ => h119)
  have h137 := advance_search (n := 9340191) (s := 17879680) (p := 49) (r := 3) h136
  have h138 := split_prime (n := 9340191) (s := 17879680) (p := 47) (r := 3) (by decide) h137 (fun _ => h118)
  have h139 := advance_search (n := 9340191) (s := 17879680) (p := 45) (r := 3) h138
  have h140 := split_prime (n := 9340191) (s := 17879680) (p := 43) (r := 3) (by decide) h139 (fun _ => h117)
  have h141 := split_prime (n := 9340191) (s := 17879680) (p := 41) (r := 3) (by decide) h140 (fun _ => h75)
  have h142 := advance_search (n := 9340191) (s := 17879680) (p := 39) (r := 3) h141
  have h143 := split_prime (n := 9340191) (s := 17879680) (p := 37) (r := 3) (by decide) h142 (fun _ => h74)
  have h144 := advance_search (n := 9340191) (s := 17879680) (p := 33) (r := 3) h143
  have h145 := split_prime (n := 9340191) (s := 17879680) (p := 31) (r := 3) (by decide) h144 (fun _ => h73)
  have h146 := split_prime (n := 9340191) (s := 17879680) (p := 29) (r := 3) (by decide) h145 (fun _ => h5)
  have h147 := advance_search (n := 9340191) (s := 17879680) (p := 25) (r := 3) h146
  have h148 := split_prime (n := 9340191) (s := 17879680) (p := 23) (r := 3) (by decide) h147 (fun _ => h4)
  have h149 := split_jump (n := 9340191) (s := 17879680) (p := 21) (B := 21) (r := 3) (by decide) (by decide) h148
  have h150 := power 491589 893984 19 2 4 (by decide +kernel)
  have h151 := split_power (n := 491589) (s := 893984) (p := 19) (e := 1) (r := 4) h149 h150
  have h152 := scan 11306547 21455616 25 4 (by decide +kernel)
  have h153 := power 260050581 494373152 29 1 3 (by decide +kernel)
  have h154 := power 260050581 494373152 31 1 3 (by decide +kernel)
  have h155 := power 260050581 494373152 37 1 3 (by decide +kernel)
  have h156 := scan 260050581 494373152 39 4 (by decide +kernel)
  have h157 := split_prime (n := 260050581) (s := 494373152) (p := 37) (r := 3) (by decide) h156 (fun _ => h155)
  have h158 := advance_search (n := 260050581) (s := 494373152) (p := 33) (r := 3) h157
  have h159 := split_prime (n := 260050581) (s := 494373152) (p := 31) (r := 3) (by decide) h158 (fun _ => h154)
  have h160 := split_prime (n := 260050581) (s := 494373152) (p := 29) (r := 3) (by decide) h159 (fun _ => h153)
  have h161 := advance_search (n := 260050581) (s := 494373152) (p := 25) (r := 3) h160
  have h162 := power 491589 893984 23 3 4 (by decide +kernel)
  have h163 := split_power (n := 491589) (s := 893984) (p := 23) (e := 2) (r := 4) h161 h162
  have h164 := split_power (n := 491589) (s := 893984) (p := 23) (e := 1) (r := 4) h152 h163
  have h165 := scan 14256081 26819520 31 4 (by decide +kernel)
  have h166 := power 413426349 778660064 31 1 3 (by decide +kernel)
  have h167 := scan 413426349 778660064 33 4 (by decide +kernel)
  have h168 := split_prime (n := 413426349) (s := 778660064) (p := 31) (r := 3) (by decide) h167 (fun _ => h166)
  have h169 := power 491589 893984 29 3 4 (by decide +kernel)
  have h170 := split_power (n := 491589) (s := 893984) (p := 29) (e := 2) (r := 4) h168 h169
  have h171 := split_power (n := 491589) (s := 893984) (p := 29) (e := 1) (r := 4) h165 h170
  have h172 := power 563852583 1087084544 41 1 2 (by decide +kernel)
  have h173 := power 563852583 1087084544 43 1 2 (by decide +kernel)
  have h174 := scan 563852583 1087084544 45 3 (by decide +kernel)
  have h175 := split_prime (n := 563852583) (s := 1087084544) (p := 43) (r := 2) (by decide) h174 (fun _ => h173)
  have h176 := split_prime (n := 563852583) (s := 1087084544) (p := 41) (r := 2) (by decide) h175 (fun _ => h172)
  have h177 := advance_search (n := 563852583) (s := 1087084544) (p := 39) (r := 2) h176
  have h178 := power 15239259 28607488 37 2 3 (by decide +kernel)
  have h179 := split_power (n := 15239259) (s := 28607488) (p := 37) (e := 1) (r := 3) h177 h178
  have h180 := power 15239259 28607488 41 1 3 (by decide +kernel)
  have h181 := scan 15239259 28607488 43 4 (by decide +kernel)
  have h182 := split_prime (n := 15239259) (s := 28607488) (p := 41) (r := 3) (by decide) h181 (fun _ => h180)
  have h183 := advance_search (n := 15239259) (s := 28607488) (p := 39) (r := 3) h182
  have h184 := split_prime (n := 15239259) (s := 28607488) (p := 37) (r := 3) (by decide) h183 (fun _ => h179)
  have h185 := advance_search (n := 15239259) (s := 28607488) (p := 33) (r := 3) h184
  have h186 := power 491589 893984 31 2 4 (by decide +kernel)
  have h187 := split_power (n := 491589) (s := 893984) (p := 31) (e := 1) (r := 4) h185 h186
  have h188 := scan 491589 893984 33 5 (by decide +kernel)
  have h189 := split_prime (n := 491589) (s := 893984) (p := 31) (r := 4) (by decide) h188 (fun _ => h187)
  have h190 := split_prime (n := 491589) (s := 893984) (p := 29) (r := 4) (by decide) h189 (fun _ => h171)
  have h191 := advance_search (n := 491589) (s := 893984) (p := 25) (r := 4) h190
  have h192 := split_prime (n := 491589) (s := 893984) (p := 23) (r := 4) (by decide) h191 (fun _ => h164)
  have h193 := advance_search (n := 491589) (s := 893984) (p := 21) (r := 4) h192
  have h194 := split_prime (n := 491589) (s := 893984) (p := 19) (r := 4) (by decide) h193 (fun _ => h151)
  have h195 := power 1701 2912 17 3 5 (by decide +kernel)
  have h196 := split_power (n := 1701) (s := 2912) (p := 17) (e := 2) (r := 5) h194 h195
  have h197 := split_power (n := 1701) (s := 2912) (p := 17) (e := 1) (r := 5) h3 h196
  have h198 := scan 743337 1397760 25 4 (by decide +kernel)
  have h199 := power 17096751 32206720 29 1 3 (by decide +kernel)
  have h200 := power 529999281 1030615040 37 1 2 (by decide +kernel)
  have h201 := power 529999281 1030615040 41 1 2 (by decide +kernel)
  have h202 := power 529999281 1030615040 43 1 2 (by decide +kernel)
  have h203 := power 529999281 1030615040 47 1 2 (by decide +kernel)
  have h204 := power 529999281 1030615040 53 1 2 (by decide +kernel)
  have h205 := power 529999281 1030615040 59 1 2 (by decide +kernel)
  have h206 := power 529999281 1030615040 61 1 2 (by decide +kernel)
  have h207 := power 529999281 1030615040 67 1 2 (by decide +kernel)
  have h208 := scan 529999281 1030615040 69 3 (by decide +kernel)
  have h209 := split_prime (n := 529999281) (s := 1030615040) (p := 67) (r := 2) (by decide) h208 (fun _ => h207)
  have h210 := advance_search (n := 529999281) (s := 1030615040) (p := 63) (r := 2) h209
  have h211 := split_prime (n := 529999281) (s := 1030615040) (p := 61) (r := 2) (by decide) h210 (fun _ => h206)
  have h212 := split_prime (n := 529999281) (s := 1030615040) (p := 59) (r := 2) (by decide) h211 (fun _ => h205)
  have h213 := advance_search (n := 529999281) (s := 1030615040) (p := 55) (r := 2) h212
  have h214 := split_prime (n := 529999281) (s := 1030615040) (p := 53) (r := 2) (by decide) h213 (fun _ => h204)
  have h215 := advance_search (n := 529999281) (s := 1030615040) (p := 49) (r := 2) h214
  have h216 := split_prime (n := 529999281) (s := 1030615040) (p := 47) (r := 2) (by decide) h215 (fun _ => h203)
  have h217 := advance_search (n := 529999281) (s := 1030615040) (p := 45) (r := 2) h216
  have h218 := split_prime (n := 529999281) (s := 1030615040) (p := 43) (r := 2) (by decide) h217 (fun _ => h202)
  have h219 := split_prime (n := 529999281) (s := 1030615040) (p := 41) (r := 2) (by decide) h218 (fun _ => h201)
  have h220 := advance_search (n := 529999281) (s := 1030615040) (p := 39) (r := 2) h219
  have h221 := split_prime (n := 529999281) (s := 1030615040) (p := 37) (r := 2) (by decide) h220 (fun _ => h200)
  have h222 := split_jump (n := 529999281) (s := 1030615040) (p := 33) (B := 35) (r := 2) (by decide) (by decide) h221
  have h223 := power 17096751 32206720 31 2 3 (by decide +kernel)
  have h224 := split_power (n := 17096751) (s := 32206720) (p := 31) (e := 1) (r := 3) h222 h223
  have h225 := power 17096751 32206720 37 1 3 (by decide +kernel)
  have h226 := power 17096751 32206720 41 1 3 (by decide +kernel)
  have h227 := power 17096751 32206720 43 1 3 (by decide +kernel)
  have h228 := scan 17096751 32206720 45 4 (by decide +kernel)
  have h229 := split_prime (n := 17096751) (s := 32206720) (p := 43) (r := 3) (by decide) h228 (fun _ => h227)
  have h230 := split_prime (n := 17096751) (s := 32206720) (p := 41) (r := 3) (by decide) h229 (fun _ => h226)
  have h231 := advance_search (n := 17096751) (s := 32206720) (p := 39) (r := 3) h230
  have h232 := split_prime (n := 17096751) (s := 32206720) (p := 37) (r := 3) (by decide) h231 (fun _ => h225)
  have h233 := advance_search (n := 17096751) (s := 32206720) (p := 33) (r := 3) h232
  have h234 := split_prime (n := 17096751) (s := 32206720) (p := 31) (r := 3) (by decide) h233 (fun _ => h224)
  have h235 := split_prime (n := 17096751) (s := 32206720) (p := 29) (r := 3) (by decide) h234 (fun _ => h199)
  have h236 := advance_search (n := 17096751) (s := 32206720) (p := 25) (r := 3) h235
  have h237 := power 32319 58240 23 3 4 (by decide +kernel)
  have h238 := split_power (n := 32319) (s := 58240) (p := 23) (e := 2) (r := 4) h236 h237
  have h239 := split_power (n := 32319) (s := 58240) (p := 23) (e := 1) (r := 4) h198 h238
  have h240 := scan 937251 1747200 31 4 (by decide +kernel)
  have h241 := power 842588649 1623265280 37 1 2 (by decide +kernel)
  have h242 := power 842588649 1623265280 41 1 2 (by decide +kernel)
  have h243 := power 842588649 1623265280 43 1 2 (by decide +kernel)
  have h244 := scan 842588649 1623265280 45 3 (by decide +kernel)
  have h245 := split_prime (n := 842588649) (s := 1623265280) (p := 43) (r := 2) (by decide) h244 (fun _ => h243)
  have h246 := split_prime (n := 842588649) (s := 1623265280) (p := 41) (r := 2) (by decide) h245 (fun _ => h242)
  have h247 := advance_search (n := 842588649) (s := 1623265280) (p := 39) (r := 2) h246
  have h248 := split_prime (n := 842588649) (s := 1623265280) (p := 37) (r := 2) (by decide) h247 (fun _ => h241)
  have h249 := advance_search (n := 842588649) (s := 1623265280) (p := 33) (r := 2) h248
  have h250 := power 27180279 50727040 31 2 3 (by decide +kernel)
  have h251 := split_power (n := 27180279) (s := 50727040) (p := 31) (e := 1) (r := 3) h249 h250
  have h252 := scan 27180279 50727040 33 4 (by decide +kernel)
  have h253 := split_prime (n := 27180279) (s := 50727040) (p := 31) (r := 3) (by decide) h252 (fun _ => h251)
  have h254 := power 32319 58240 29 3 4 (by decide +kernel)
  have h255 := split_power (n := 32319) (s := 58240) (p := 29) (e := 2) (r := 4) h253 h254
  have h256 := split_power (n := 32319) (s := 58240) (p := 29) (e := 1) (r := 4) h240 h255
  have h257 := power 1001889 1863680 37 1 3 (by decide +kernel)
  have h258 := power 1001889 1863680 41 1 3 (by decide +kernel)
  have h259 := scan 1001889 1863680 43 4 (by decide +kernel)
  have h260 := split_prime (n := 1001889) (s := 1863680) (p := 41) (r := 3) (by decide) h259 (fun _ => h258)
  have h261 := advance_search (n := 1001889) (s := 1863680) (p := 39) (r := 3) h260
  have h262 := split_prime (n := 1001889) (s := 1863680) (p := 37) (r := 3) (by decide) h261 (fun _ => h257)
  have h263 := advance_search (n := 1001889) (s := 1863680) (p := 33) (r := 3) h262
  have h264 := power 32319 58240 31 2 4 (by decide +kernel)
  have h265 := split_power (n := 32319) (s := 58240) (p := 31) (e := 1) (r := 4) h263 h264
  have h266 := scan 32319 58240 33 5 (by decide +kernel)
  have h267 := split_prime (n := 32319) (s := 58240) (p := 31) (r := 4) (by decide) h266 (fun _ => h265)
  have h268 := split_prime (n := 32319) (s := 58240) (p := 29) (r := 4) (by decide) h267 (fun _ => h256)
  have h269 := advance_search (n := 32319) (s := 58240) (p := 25) (r := 4) h268
  have h270 := split_prime (n := 32319) (s := 58240) (p := 23) (r := 4) (by decide) h269 (fun _ => h239)
  have h271 := advance_search (n := 32319) (s := 58240) (p := 21) (r := 4) h270
  have h272 := power 1701 2912 19 2 5 (by decide +kernel)
  have h273 := split_power (n := 1701) (s := 2912) (p := 19) (e := 1) (r := 5) h271 h272
  have h274 := scan 39123 69888 25 5 (by decide +kernel)
  have h275 := power 899829 1610336 29 1 4 (by decide +kernel)
  have h276 := scan 899829 1610336 31 5 (by decide +kernel)
  have h277 := split_prime (n := 899829) (s := 1610336) (p := 29) (r := 4) (by decide) h276 (fun _ => h275)
  have h278 := advance_search (n := 899829) (s := 1610336) (p := 25) (r := 4) h277
  have h279 := power 1701 2912 23 3 5 (by decide +kernel)
  have h280 := split_power (n := 1701) (s := 2912) (p := 23) (e := 2) (r := 5) h278 h279
  have h281 := split_power (n := 1701) (s := 2912) (p := 23) (e := 1) (r := 5) h274 h280
  have h282 := scan 1701 2912 25 6 (by decide +kernel)
  have h283 := split_prime (n := 1701) (s := 2912) (p := 23) (r := 5) (by decide) h282 (fun _ => h281)
  have h284 := advance_search (n := 1701) (s := 2912) (p := 21) (r := 5) h283
  have h285 := split_prime (n := 1701) (s := 2912) (p := 19) (r := 5) (by decide) h284 (fun _ => h273)
  have h286 := split_prime (n := 1701) (s := 2912) (p := 17) (r := 5) (by decide) h285 (fun _ => h197)
  have h287 := advance_search (n := 1701) (s := 2912) (p := 15) (r := 5) h286
  have h288 := split_prime (n := 1701) (s := 2912) (p := 13) (r := 5) (by decide) h287 (fun _ => h2)
  have h289 := split_prime (n := 1701) (s := 2912) (p := 11) (r := 5) (by decide) h288 (fun _ => h1)
  have h290 := advance_search (n := 1701) (s := 2912) (p := 9) (r := 5) h289
  have h291 := scan 11907 20748 9 6 (by decide +kernel)
  have h292 := power 83349 145600 11 1 5 (by decide +kernel)
  have h293 := power 83349 145600 13 1 5 (by decide +kernel)
  have h294 := power 83349 145600 17 1 5 (by decide +kernel)
  have h295 := power 1583631 2912000 23 1 4 (by decide +kernel)
  have h296 := power 1583631 2912000 29 1 4 (by decide +kernel)
  have h297 := power 49092561 93184000 37 1 3 (by decide +kernel)
  have h298 := power 49092561 93184000 41 1 3 (by decide +kernel)
  have h299 := power 49092561 93184000 43 1 3 (by decide +kernel)
  have h300 := scan 49092561 93184000 45 4 (by decide +kernel)
  have h301 := split_prime (n := 49092561) (s := 93184000) (p := 43) (r := 3) (by decide) h300 (fun _ => h299)
  have h302 := split_prime (n := 49092561) (s := 93184000) (p := 41) (r := 3) (by decide) h301 (fun _ => h298)
  have h303 := advance_search (n := 49092561) (s := 93184000) (p := 39) (r := 3) h302
  have h304 := split_prime (n := 49092561) (s := 93184000) (p := 37) (r := 3) (by decide) h303 (fun _ => h297)
  have h305 := advance_search (n := 49092561) (s := 93184000) (p := 33) (r := 3) h304
  have h306 := power 1583631 2912000 31 2 4 (by decide +kernel)
  have h307 := split_power (n := 1583631) (s := 2912000) (p := 31) (e := 1) (r := 4) h305 h306
  have h308 := power 1583631 2912000 37 1 4 (by decide +kernel)
  have h309 := power 1583631 2912000 41 1 4 (by decide +kernel)
  have h310 := power 1583631 2912000 43 1 4 (by decide +kernel)
  have h311 := scan 1583631 2912000 45 5 (by decide +kernel)
  have h312 := split_prime (n := 1583631) (s := 2912000) (p := 43) (r := 4) (by decide) h311 (fun _ => h310)
  have h313 := split_prime (n := 1583631) (s := 2912000) (p := 41) (r := 4) (by decide) h312 (fun _ => h309)
  have h314 := advance_search (n := 1583631) (s := 2912000) (p := 39) (r := 4) h313
  have h315 := split_prime (n := 1583631) (s := 2912000) (p := 37) (r := 4) (by decide) h314 (fun _ => h308)
  have h316 := advance_search (n := 1583631) (s := 2912000) (p := 33) (r := 4) h315
  have h317 := split_prime (n := 1583631) (s := 2912000) (p := 31) (r := 4) (by decide) h316 (fun _ => h307)
  have h318 := split_prime (n := 1583631) (s := 2912000) (p := 29) (r := 4) (by decide) h317 (fun _ => h296)
  have h319 := advance_search (n := 1583631) (s := 2912000) (p := 25) (r := 4) h318
  have h320 := split_prime (n := 1583631) (s := 2912000) (p := 23) (r := 4) (by decide) h319 (fun _ => h295)
  have h321 := advance_search (n := 1583631) (s := 2912000) (p := 21) (r := 4) h320
  have h322 := power 83349 145600 19 2 5 (by decide +kernel)
  have h323 := split_power (n := 83349) (s := 145600) (p := 19) (e := 1) (r := 5) h321 h322
  have h324 := scan 83349 145600 21 6 (by decide +kernel)
  have h325 := split_prime (n := 83349) (s := 145600) (p := 19) (r := 5) (by decide) h324 (fun _ => h323)
  have h326 := split_prime (n := 83349) (s := 145600) (p := 17) (r := 5) (by decide) h325 (fun _ => h294)
  have h327 := advance_search (n := 83349) (s := 145600) (p := 15) (r := 5) h326
  have h328 := split_prime (n := 83349) (s := 145600) (p := 13) (r := 5) (by decide) h327 (fun _ => h293)
  have h329 := split_prime (n := 83349) (s := 145600) (p := 11) (r := 5) (by decide) h328 (fun _ => h292)
  have h330 := advance_search (n := 83349) (s := 145600) (p := 9) (r := 5) h329
  have h331 := power 583443 1019564 11 1 5 (by decide +kernel)
  have h332 := power 583443 1019564 13 1 5 (by decide +kernel)
  have h333 := power 583443 1019564 17 1 5 (by decide +kernel)
  have h334 := power 11085417 20391280 23 1 4 (by decide +kernel)
  have h335 := power 11085417 20391280 29 1 4 (by decide +kernel)
  have h336 := power 11085417 20391280 31 1 4 (by decide +kernel)
  have h337 := scan 11085417 20391280 33 5 (by decide +kernel)
  have h338 := split_prime (n := 11085417) (s := 20391280) (p := 31) (r := 4) (by decide) h337 (fun _ => h336)
  have h339 := split_prime (n := 11085417) (s := 20391280) (p := 29) (r := 4) (by decide) h338 (fun _ => h335)
  have h340 := advance_search (n := 11085417) (s := 20391280) (p := 25) (r := 4) h339
  have h341 := split_prime (n := 11085417) (s := 20391280) (p := 23) (r := 4) (by decide) h340 (fun _ => h334)
  have h342 := advance_search (n := 11085417) (s := 20391280) (p := 21) (r := 4) h341
  have h343 := power 583443 1019564 19 2 5 (by decide +kernel)
  have h344 := split_power (n := 583443) (s := 1019564) (p := 19) (e := 1) (r := 5) h342 h343
  have h345 := scan 583443 1019564 21 6 (by decide +kernel)
  have h346 := split_prime (n := 583443) (s := 1019564) (p := 19) (r := 5) (by decide) h345 (fun _ => h344)
  have h347 := split_prime (n := 583443) (s := 1019564) (p := 17) (r := 5) (by decide) h346 (fun _ => h333)
  have h348 := advance_search (n := 583443) (s := 1019564) (p := 15) (r := 5) h347
  have h349 := split_prime (n := 583443) (s := 1019564) (p := 13) (r := 5) (by decide) h348 (fun _ => h332)
  have h350 := split_prime (n := 583443) (s := 1019564) (p := 11) (r := 5) (by decide) h349 (fun _ => h331)
  have h351 := advance_search (n := 583443) (s := 1019564) (p := 9) (r := 5) h350
  have h352 := power 243 364 7 5 6 (by decide +kernel)
  have h353 := split_power (n := 243) (s := 364) (p := 7) (e := 4) (r := 6) h351 h352
  have h354 := split_power (n := 243) (s := 364) (p := 7) (e := 3) (r := 6) h330 h353
  have h355 := split_power (n := 243) (s := 364) (p := 7) (e := 2) (r := 6) h291 h354
  have h356 := split_power (n := 243) (s := 364) (p := 7) (e := 1) (r := 6) h290 h355
  have h357 := power 2673 4368 13 1 5 (by decide +kernel)
  have h358 := scan 45441 78624 19 5 (by decide +kernel)
  have h359 := power 772497 1340976 19 1 4 (by decide +kernel)
  have h360 := scan 772497 1340976 21 5 (by decide +kernel)
  have h361 := split_prime (n := 772497) (s := 1340976) (p := 19) (r := 4) (by decide) h360 (fun _ => h359)
  have h362 := power 2673 4368 17 3 5 (by decide +kernel)
  have h363 := split_power (n := 2673) (s := 4368) (p := 17) (e := 2) (r := 5) h361 h362
  have h364 := split_power (n := 2673) (s := 4368) (p := 17) (e := 1) (r := 5) h358 h363
  have h365 := scan 50787 87360 21 5 (by decide +kernel)
  have h366 := power 2673 4368 19 2 5 (by decide +kernel)
  have h367 := split_power (n := 2673) (s := 4368) (p := 19) (e := 1) (r := 5) h365 h366
  have h368 := scan 2673 4368 21 6 (by decide +kernel)
  have h369 := split_prime (n := 2673) (s := 4368) (p := 19) (r := 5) (by decide) h368 (fun _ => h367)
  have h370 := split_prime (n := 2673) (s := 4368) (p := 17) (r := 5) (by decide) h369 (fun _ => h364)
  have h371 := advance_search (n := 2673) (s := 4368) (p := 15) (r := 5) h370
  have h372 := split_prime (n := 2673) (s := 4368) (p := 13) (r := 5) (by decide) h371 (fun _ => h357)
  have h373 := power 29403 48412 13 1 5 (by decide +kernel)
  have h374 := scan 499851 871416 19 5 (by decide +kernel)
  have h375 := power 8497467 14862484 19 1 4 (by decide +kernel)
  have h376 := power 8497467 14862484 23 1 4 (by decide +kernel)
  have h377 := scan 8497467 14862484 25 5 (by decide +kernel)
  have h378 := split_prime (n := 8497467) (s := 14862484) (p := 23) (r := 4) (by decide) h377 (fun _ => h376)
  have h379 := advance_search (n := 8497467) (s := 14862484) (p := 21) (r := 4) h378
  have h380 := split_prime (n := 8497467) (s := 14862484) (p := 19) (r := 4) (by decide) h379 (fun _ => h375)
  have h381 := power 29403 48412 17 3 5 (by decide +kernel)
  have h382 := split_power (n := 29403) (s := 48412) (p := 17) (e := 2) (r := 5) h380 h381
  have h383 := split_power (n := 29403) (s := 48412) (p := 17) (e := 1) (r := 5) h374 h382
  have h384 := scan 29403 48412 19 6 (by decide +kernel)
  have h385 := split_prime (n := 29403) (s := 48412) (p := 17) (r := 5) (by decide) h384 (fun _ => h383)
  have h386 := advance_search (n := 29403) (s := 48412) (p := 15) (r := 5) h385
  have h387 := split_prime (n := 29403) (s := 48412) (p := 13) (r := 5) (by decide) h386 (fun _ => h373)
  have h388 := scan 323433 532896 13 6 (by decide +kernel)
  have h389 := power 243 364 11 4 6 (by decide +kernel)
  have h390 := split_power (n := 243) (s := 364) (p := 11) (e := 3) (r := 6) h388 h389
  have h391 := split_power (n := 243) (s := 364) (p := 11) (e := 2) (r := 6) h387 h390
  have h392 := split_power (n := 243) (s := 364) (p := 11) (e := 1) (r := 6) h372 h391
  have h393 := scan 243 364 13 7 (by decide +kernel)
  have h394 := split_prime (n := 243) (s := 364) (p := 11) (r := 6) (by decide) h393 (fun _ => h392)
  have h395 := advance_search (n := 243) (s := 364) (p := 9) (r := 6) h394
  have h396 := split_prime (n := 243) (s := 364) (p := 7) (r := 6) (by decide) h395 (fun _ => h356)
  exact h396

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem length8 : (State.scan 243 364 7 8).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := power 1701 2912 11 1 6 (by decide +kernel)
  have h2 := power 1701 2912 13 1 6 (by decide +kernel)
  have h3 := power 1701 2912 17 1 6 (by decide +kernel)
  have h4 := power 32319 58240 23 1 5 (by decide +kernel)
  have h5 := power 32319 58240 29 1 5 (by decide +kernel)
  have h6 := power 32319 58240 31 1 5 (by decide +kernel)
  have h7 := scan 32319 58240 33 6 (by decide +kernel)
  have h8 := split_prime (n := 32319) (s := 58240) (p := 31) (r := 5) (by decide) h7 (fun _ => h6)
  have h9 := split_prime (n := 32319) (s := 58240) (p := 29) (r := 5) (by decide) h8 (fun _ => h5)
  have h10 := advance_search (n := 32319) (s := 58240) (p := 25) (r := 5) h9
  have h11 := split_prime (n := 32319) (s := 58240) (p := 23) (r := 5) (by decide) h10 (fun _ => h4)
  have h12 := advance_search (n := 32319) (s := 58240) (p := 21) (r := 5) h11
  have h13 := power 1701 2912 19 2 6 (by decide +kernel)
  have h14 := split_power (n := 1701) (s := 2912) (p := 19) (e := 1) (r := 6) h12 h13
  have h15 := scan 1701 2912 21 7 (by decide +kernel)
  have h16 := split_prime (n := 1701) (s := 2912) (p := 19) (r := 6) (by decide) h15 (fun _ => h14)
  have h17 := split_prime (n := 1701) (s := 2912) (p := 17) (r := 6) (by decide) h16 (fun _ => h3)
  have h18 := advance_search (n := 1701) (s := 2912) (p := 15) (r := 6) h17
  have h19 := split_prime (n := 1701) (s := 2912) (p := 13) (r := 6) (by decide) h18 (fun _ => h2)
  have h20 := split_prime (n := 1701) (s := 2912) (p := 11) (r := 6) (by decide) h19 (fun _ => h1)
  have h21 := advance_search (n := 1701) (s := 2912) (p := 9) (r := 6) h20
  have h22 := power 243 364 7 2 7 (by decide +kernel)
  have h23 := split_power (n := 243) (s := 364) (p := 7) (e := 1) (r := 7) h21 h22
  have h24 := scan 2673 4368 13 7 (by decide +kernel)
  have h25 := power 243 364 11 2 7 (by decide +kernel)
  have h26 := split_power (n := 243) (s := 364) (p := 11) (e := 1) (r := 7) h24 h25
  have h27 := scan 243 364 13 8 (by decide +kernel)
  have h28 := split_prime (n := 243) (s := 364) (p := 11) (r := 7) (by decide) h27 (fun _ => h26)
  have h29 := advance_search (n := 243) (s := 364) (p := 9) (r := 7) h28
  have h30 := split_prime (n := 243) (s := 364) (p := 7) (r := 7) (by decide) h29 (fun _ => h23)
  exact h30

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem length9 : (State.scan 243 364 7 9).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := scan 243 364 7 9 (by decide +kernel)
  exact h1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem length10 : (State.scan 243 364 7 10).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := scan 243 364 7 10 (by decide +kernel)
  exact h1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem length11 : (State.scan 243 364 7 11).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := scan 243 364 7 11 (by decide +kernel)
  exact h1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd many count deficiency primeEq positive small noSubset
  apply prefixTinyImpossible (allowed := fun n => True) _ value (by decide) noFive
    base prime coprime largest (by omega) odd many count deficiency primeEq bound positive noSubset small
  intro r lo hi hr
  have range : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact length4
  · exact length5
  · exact length6
  · exact length7
  · exact length8
  · exact length9
  · exact length10
  · exact length11
