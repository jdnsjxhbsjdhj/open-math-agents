import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
For valuation 6 with no factor five, partition by the next prime powers.
The excess is a multiple of the gcd of each prefix and its divisor sum.
Discard prefixes for which every such multiple below 147 is represented
by a subset of divisors. Bound the last two primes simultaneously.

Adapted Maurizio Parton’s coordinates and residue criterion with Codex
(building on #15985), and @eljot1994’s evaluator with Claude Code in
#357250. This partition and the two-prime checker use direct kernel checks.
-/

namespace OddWeirdTinyCase2Coordinates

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


end OddWeirdTinyCase2Coordinates

namespace OddWeirdTinyCase2Coordinates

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

end OddWeirdTinyCase2Coordinates


/-
Tail bounds of the search calculus used by the certificate checker.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

Adapted from the verified Core module of the original search (itself extending H4,
PR #149992). This file uses it for `Search (3^4*7^1) (powerSum 3 4*powerSum 7 1) 9 5`.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdTinyCase2Coordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdTinyCase2Coordinates

namespace OddWeirdTinyCase2Coordinates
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

end OddWeirdTinyCase2Coordinates

namespace OddWeirdTinyCase2Coordinates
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

end OddWeirdTinyCase2Coordinates






namespace OddWeirdTinyCase2Intervals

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


end OddWeirdTinyCase2Intervals

namespace OddWeirdTinyCase2Residues

open OddWeirdTinyCase2Intervals Finset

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

end OddWeirdTinyCase2Residues


namespace OddWeirdTinyCase2Terminal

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

end OddWeirdTinyCase2Terminal

namespace OddWeirdTinyCase2Arithmetic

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

end OddWeirdTinyCase2Arithmetic

namespace OddWeirdTinyCase2Floors

open OddWeirdTinyCase2Coordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdTinyCase2Arithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdTinyCase2Arithmetic.primeTest_true p).mpr prime)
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

end OddWeirdTinyCase2Floors

namespace OddWeirdTinyCase2Floors

open OddWeirdTinyCase2Coordinates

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

end OddWeirdTinyCase2Floors

namespace OddWeirdTinyCase2Floors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdTinyCase2Arithmetic.primeTest p = true := by
  change (if OddWeirdTinyCase2Arithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdTinyCase2Arithmetic.primeTest p = true
  by_cases test : OddWeirdTinyCase2Arithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdTinyCase2Arithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdTinyCase2Arithmetic.primeTest_true]
  · exact OddWeirdTinyCase2Arithmetic.primeTest_true p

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

end OddWeirdTinyCase2Floors

namespace OddWeirdTinyCase2Arithmetic

open OddWeirdTinyCase2Coordinates OddWeirdTinyCase2Floors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdTinyCase2Terminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdTinyCase2Terminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdTinyCase2Terminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdTinyCase2Terminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdTinyCase2Terminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdTinyCase2Residues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdTinyCase2Terminal.powerSum q e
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
  exact candidate.1 (OddWeirdTinyCase2Residues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdTinyCase2Residues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdTinyCase2Residues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdTinyCase2Terminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdTinyCase2Terminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdTinyCase2Terminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdTinyCase2Residues.closed n s || OddWeirdTinyCase2Terminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdTinyCase2Terminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdTinyCase2Terminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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


open OddWeirdTinyCase2Coordinates OddWeirdTinyCase2Floors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdTinyCase2Terminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdTinyCase2Terminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdTinyCase2Terminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdTinyCase2Arithmetic

namespace OddWeirdTinyCase2Arithmetic
open OddWeirdTinyCase2Coordinates
open OddWeirdTinyCase2Floors OddWeirdTinyCase2Residues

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
  OddWeirdTinyCase2Terminal.checkTerminal (10^21) n s p || (fclosed n s || !(primeFast (OddWeirdTinyCase2Terminal.lastPrime n s)))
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
  let total := sigma*OddWeirdTinyCase2Terminal.powerSum q e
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

end OddWeirdTinyCase2Arithmetic

open OddWeirdTinyCase2Arithmetic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem length4 : (State.scan 729 1093 7 4).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := scan 56133 104928 13 2 (by decide +kernel)
  have h2 := scan 617463 1162952 13 2 (by decide +kernel)
  have h3 := scan 6792093 12801216 13 2 (by decide +kernel)
  have h4 := scan 74713023 140822120 13 2 (by decide +kernel)
  have h5 := power 5103 8744 11 5 2 (by decide +kernel)
  have h6 := split_power (n := 5103) (s := 8744) (p := 11) (e := 4) (r := 2) h4 h5
  have h7 := split_power (n := 5103) (s := 8744) (p := 11) (e := 3) (r := 2) h3 h6
  have h8 := split_power (n := 5103) (s := 8744) (p := 11) (e := 2) (r := 2) h2 h7
  have h9 := split_power (n := 5103) (s := 8744) (p := 11) (e := 1) (r := 2) h1 h8
  have h10 := power 5103 8744 13 1 2 (by decide +kernel)
  have h11 := scan 5103 8744 15 3 (by decide +kernel)
  have h12 := split_prime (n := 5103) (s := 8744) (p := 13) (r := 2) (by decide) h11 (fun _ => h10)
  have h13 := split_prime (n := 5103) (s := 8744) (p := 11) (r := 2) (by decide) h12 (fun _ => h9)
  have h14 := advance_search (n := 5103) (s := 8744) (p := 9) (r := 2) h13
  have h15 := power 35721 62301 11 1 2 (by decide +kernel)
  have h16 := scan 35721 62301 13 3 (by decide +kernel)
  have h17 := split_prime (n := 35721) (s := 62301) (p := 11) (r := 2) (by decide) h16 (fun _ => h15)
  have h18 := advance_search (n := 35721) (s := 62301) (p := 9) (r := 2) h17
  have h19 := scan 2750517 5246400 13 2 (by decide +kernel)
  have h20 := scan 30255687 58147600 13 2 (by decide +kernel)
  have h21 := scan 332812557 640060800 13 2 (by decide +kernel)
  have h22 := power 250047 437200 11 4 2 (by decide +kernel)
  have h23 := split_power (n := 250047) (s := 437200) (p := 11) (e := 3) (r := 2) h21 h22
  have h24 := split_power (n := 250047) (s := 437200) (p := 11) (e := 2) (r := 2) h20 h23
  have h25 := split_power (n := 250047) (s := 437200) (p := 11) (e := 1) (r := 2) h19 h24
  have h26 := scan 3250611 6120800 15 2 (by decide +kernel)
  have h27 := scan 42257943 80007600 15 2 (by decide +kernel)
  have h28 := power 250047 437200 13 3 2 (by decide +kernel)
  have h29 := split_power (n := 250047) (s := 437200) (p := 13) (e := 2) (r := 2) h27 h28
  have h30 := split_power (n := 250047) (s := 437200) (p := 13) (e := 1) (r := 2) h26 h29
  have h31 := scan 250047 437200 15 3 (by decide +kernel)
  have h32 := split_prime (n := 250047) (s := 437200) (p := 13) (r := 2) (by decide) h31 (fun _ => h30)
  have h33 := split_prime (n := 250047) (s := 437200) (p := 11) (r := 2) (by decide) h32 (fun _ => h25)
  have h34 := advance_search (n := 250047) (s := 437200) (p := 9) (r := 2) h33
  have h35 := scan 19253619 36737916 13 2 (by decide +kernel)
  have h36 := power 1750329 3061493 11 2 2 (by decide +kernel)
  have h37 := split_power (n := 1750329) (s := 3061493) (p := 11) (e := 1) (r := 2) h35 h36
  have h38 := scan 22754277 42860902 15 2 (by decide +kernel)
  have h39 := scan 295805601 560253219 15 2 (by decide +kernel)
  have h40 := power 1750329 3061493 13 3 2 (by decide +kernel)
  have h41 := split_power (n := 1750329) (s := 3061493) (p := 13) (e := 2) (r := 2) h39 h40
  have h42 := split_power (n := 1750329) (s := 3061493) (p := 13) (e := 1) (r := 2) h38 h41
  have h43 := scan 1750329 3061493 15 3 (by decide +kernel)
  have h44 := split_prime (n := 1750329) (s := 3061493) (p := 13) (r := 2) (by decide) h43 (fun _ => h42)
  have h45 := split_prime (n := 1750329) (s := 3061493) (p := 11) (r := 2) (by decide) h44 (fun _ => h37)
  have h46 := advance_search (n := 1750329) (s := 3061493) (p := 9) (r := 2) h45
  have h47 := scan 12252303 21431544 9 3 (by decide +kernel)
  have h48 := power 85766121 150021901 11 1 2 (by decide +kernel)
  have h49 := scan 85766121 150021901 13 3 (by decide +kernel)
  have h50 := split_prime (n := 85766121) (s := 150021901) (p := 11) (r := 2) (by decide) h49 (fun _ => h48)
  have h51 := advance_search (n := 85766121) (s := 150021901) (p := 9) (r := 2) h50
  have h52 := power 600362847 1050154400 11 1 2 (by decide +kernel)
  have h53 := scan 600362847 1050154400 13 3 (by decide +kernel)
  have h54 := split_prime (n := 600362847) (s := 1050154400) (p := 11) (r := 2) (by decide) h53 (fun _ => h52)
  have h55 := advance_search (n := 600362847) (s := 1050154400) (p := 9) (r := 2) h54
  have h56 := power 729 1093 7 8 3 (by decide +kernel)
  have h57 := split_power (n := 729) (s := 1093) (p := 7) (e := 7) (r := 3) h55 h56
  have h58 := split_power (n := 729) (s := 1093) (p := 7) (e := 6) (r := 3) h51 h57
  have h59 := split_power (n := 729) (s := 1093) (p := 7) (e := 5) (r := 3) h47 h58
  have h60 := split_power (n := 729) (s := 1093) (p := 7) (e := 4) (r := 3) h46 h59
  have h61 := split_power (n := 729) (s := 1093) (p := 7) (e := 3) (r := 3) h34 h60
  have h62 := split_power (n := 729) (s := 1093) (p := 7) (e := 2) (r := 3) h18 h61
  have h63 := split_power (n := 729) (s := 1093) (p := 7) (e := 1) (r := 3) h14 h62
  have h64 := scan 729 1093 9 4 (by decide +kernel)
  have h65 := split_prime (n := 729) (s := 1093) (p := 7) (r := 3) (by decide) h64 (fun _ => h63)
  exact h65

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem length5 : (State.scan 729 1093 7 5).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := scan 954261 1888704 19 2 (by decide +kernel)
  have h2 := power 16222437 32212896 139 1 1 (by decide +kernel)
  have h3 := power 16222437 32212896 149 1 1 (by decide +kernel)
  have h4 := power 16222437 32212896 151 1 1 (by decide +kernel)
  have h5 := power 16222437 32212896 157 1 1 (by decide +kernel)
  have h6 := power 16222437 32212896 163 1 1 (by decide +kernel)
  have h7 := power 16222437 32212896 167 1 1 (by decide +kernel)
  have h8 := power 16222437 32212896 173 1 1 (by decide +kernel)
  have h9 := power 16222437 32212896 179 1 1 (by decide +kernel)
  have h10 := power 16222437 32212896 181 1 1 (by decide +kernel)
  have h11 := power 16222437 32212896 191 1 1 (by decide +kernel)
  have h12 := power 16222437 32212896 193 1 1 (by decide +kernel)
  have h13 := power 16222437 32212896 197 1 1 (by decide +kernel)
  have h14 := power 16222437 32212896 199 1 1 (by decide +kernel)
  have h15 := power 16222437 32212896 211 1 1 (by decide +kernel)
  have h16 := power 16222437 32212896 223 1 1 (by decide +kernel)
  have h17 := power 16222437 32212896 227 1 1 (by decide +kernel)
  have h18 := power 16222437 32212896 229 1 1 (by decide +kernel)
  have h19 := power 16222437 32212896 233 1 1 (by decide +kernel)
  have h20 := power 16222437 32212896 239 1 1 (by decide +kernel)
  have h21 := power 16222437 32212896 241 1 1 (by decide +kernel)
  have h22 := power 16222437 32212896 251 1 1 (by decide +kernel)
  have h23 := power 16222437 32212896 257 1 1 (by decide +kernel)
  have h24 := power 16222437 32212896 263 1 1 (by decide +kernel)
  have h25 := power 16222437 32212896 269 1 1 (by decide +kernel)
  have h26 := scan 16222437 32212896 271 2 (by decide +kernel)
  have h27 := split_prime (n := 16222437) (s := 32212896) (p := 269) (r := 1) (by decide) h26 (fun _ => h25)
  have h28 := advance_search (n := 16222437) (s := 32212896) (p := 265) (r := 1) h27
  have h29 := split_prime (n := 16222437) (s := 32212896) (p := 263) (r := 1) (by decide) h28 (fun _ => h24)
  have h30 := advance_search (n := 16222437) (s := 32212896) (p := 259) (r := 1) h29
  have h31 := split_prime (n := 16222437) (s := 32212896) (p := 257) (r := 1) (by decide) h30 (fun _ => h23)
  have h32 := advance_search (n := 16222437) (s := 32212896) (p := 253) (r := 1) h31
  have h33 := split_prime (n := 16222437) (s := 32212896) (p := 251) (r := 1) (by decide) h32 (fun _ => h22)
  have h34 := advance_search (n := 16222437) (s := 32212896) (p := 243) (r := 1) h33
  have h35 := split_prime (n := 16222437) (s := 32212896) (p := 241) (r := 1) (by decide) h34 (fun _ => h21)
  have h36 := split_prime (n := 16222437) (s := 32212896) (p := 239) (r := 1) (by decide) h35 (fun _ => h20)
  have h37 := advance_search (n := 16222437) (s := 32212896) (p := 235) (r := 1) h36
  have h38 := split_prime (n := 16222437) (s := 32212896) (p := 233) (r := 1) (by decide) h37 (fun _ => h19)
  have h39 := advance_search (n := 16222437) (s := 32212896) (p := 231) (r := 1) h38
  have h40 := split_prime (n := 16222437) (s := 32212896) (p := 229) (r := 1) (by decide) h39 (fun _ => h18)
  have h41 := split_prime (n := 16222437) (s := 32212896) (p := 227) (r := 1) (by decide) h40 (fun _ => h17)
  have h42 := advance_search (n := 16222437) (s := 32212896) (p := 225) (r := 1) h41
  have h43 := split_prime (n := 16222437) (s := 32212896) (p := 223) (r := 1) (by decide) h42 (fun _ => h16)
  have h44 := advance_search (n := 16222437) (s := 32212896) (p := 213) (r := 1) h43
  have h45 := split_prime (n := 16222437) (s := 32212896) (p := 211) (r := 1) (by decide) h44 (fun _ => h15)
  have h46 := advance_search (n := 16222437) (s := 32212896) (p := 201) (r := 1) h45
  have h47 := split_prime (n := 16222437) (s := 32212896) (p := 199) (r := 1) (by decide) h46 (fun _ => h14)
  have h48 := split_prime (n := 16222437) (s := 32212896) (p := 197) (r := 1) (by decide) h47 (fun _ => h13)
  have h49 := advance_search (n := 16222437) (s := 32212896) (p := 195) (r := 1) h48
  have h50 := split_prime (n := 16222437) (s := 32212896) (p := 193) (r := 1) (by decide) h49 (fun _ => h12)
  have h51 := split_prime (n := 16222437) (s := 32212896) (p := 191) (r := 1) (by decide) h50 (fun _ => h11)
  have h52 := advance_search (n := 16222437) (s := 32212896) (p := 183) (r := 1) h51
  have h53 := split_prime (n := 16222437) (s := 32212896) (p := 181) (r := 1) (by decide) h52 (fun _ => h10)
  have h54 := split_prime (n := 16222437) (s := 32212896) (p := 179) (r := 1) (by decide) h53 (fun _ => h9)
  have h55 := advance_search (n := 16222437) (s := 32212896) (p := 175) (r := 1) h54
  have h56 := split_prime (n := 16222437) (s := 32212896) (p := 173) (r := 1) (by decide) h55 (fun _ => h8)
  have h57 := advance_search (n := 16222437) (s := 32212896) (p := 169) (r := 1) h56
  have h58 := split_prime (n := 16222437) (s := 32212896) (p := 167) (r := 1) (by decide) h57 (fun _ => h7)
  have h59 := advance_search (n := 16222437) (s := 32212896) (p := 165) (r := 1) h58
  have h60 := split_prime (n := 16222437) (s := 32212896) (p := 163) (r := 1) (by decide) h59 (fun _ => h6)
  have h61 := advance_search (n := 16222437) (s := 32212896) (p := 159) (r := 1) h60
  have h62 := split_prime (n := 16222437) (s := 32212896) (p := 157) (r := 1) (by decide) h61 (fun _ => h5)
  have h63 := advance_search (n := 16222437) (s := 32212896) (p := 153) (r := 1) h62
  have h64 := split_prime (n := 16222437) (s := 32212896) (p := 151) (r := 1) (by decide) h63 (fun _ => h4)
  have h65 := split_prime (n := 16222437) (s := 32212896) (p := 149) (r := 1) (by decide) h64 (fun _ => h3)
  have h66 := advance_search (n := 16222437) (s := 32212896) (p := 141) (r := 1) h65
  have h67 := split_prime (n := 16222437) (s := 32212896) (p := 139) (r := 1) (by decide) h66 (fun _ => h2)
  have h68 := split_jump (n := 16222437) (s := 32212896) (p := 19) (B := 137) (r := 1) (by decide) (by decide) h67
  have h69 := scan 275781429 547724160 19 2 (by decide +kernel)
  have h70 := power 4688284293 9311415648 149 1 1 (by decide +kernel)
  have h71 := power 4688284293 9311415648 151 1 1 (by decide +kernel)
  have h72 := power 4688284293 9311415648 157 1 1 (by decide +kernel)
  have h73 := power 4688284293 9311415648 163 1 1 (by decide +kernel)
  have h74 := power 4688284293 9311415648 167 1 1 (by decide +kernel)
  have h75 := power 4688284293 9311415648 173 1 1 (by decide +kernel)
  have h76 := power 4688284293 9311415648 179 1 1 (by decide +kernel)
  have h77 := power 4688284293 9311415648 181 1 1 (by decide +kernel)
  have h78 := power 4688284293 9311415648 191 1 1 (by decide +kernel)
  have h79 := power 4688284293 9311415648 193 1 1 (by decide +kernel)
  have h80 := power 4688284293 9311415648 197 1 1 (by decide +kernel)
  have h81 := power 4688284293 9311415648 199 1 1 (by decide +kernel)
  have h82 := scan 4688284293 9311415648 211 2 (by decide +kernel)
  have h83 := advance_search (n := 4688284293) (s := 9311415648) (p := 201) (r := 1) h82
  have h84 := split_prime (n := 4688284293) (s := 9311415648) (p := 199) (r := 1) (by decide) h83 (fun _ => h81)
  have h85 := split_prime (n := 4688284293) (s := 9311415648) (p := 197) (r := 1) (by decide) h84 (fun _ => h80)
  have h86 := advance_search (n := 4688284293) (s := 9311415648) (p := 195) (r := 1) h85
  have h87 := split_prime (n := 4688284293) (s := 9311415648) (p := 193) (r := 1) (by decide) h86 (fun _ => h79)
  have h88 := split_prime (n := 4688284293) (s := 9311415648) (p := 191) (r := 1) (by decide) h87 (fun _ => h78)
  have h89 := advance_search (n := 4688284293) (s := 9311415648) (p := 183) (r := 1) h88
  have h90 := split_prime (n := 4688284293) (s := 9311415648) (p := 181) (r := 1) (by decide) h89 (fun _ => h77)
  have h91 := split_prime (n := 4688284293) (s := 9311415648) (p := 179) (r := 1) (by decide) h90 (fun _ => h76)
  have h92 := advance_search (n := 4688284293) (s := 9311415648) (p := 175) (r := 1) h91
  have h93 := split_prime (n := 4688284293) (s := 9311415648) (p := 173) (r := 1) (by decide) h92 (fun _ => h75)
  have h94 := advance_search (n := 4688284293) (s := 9311415648) (p := 169) (r := 1) h93
  have h95 := split_prime (n := 4688284293) (s := 9311415648) (p := 167) (r := 1) (by decide) h94 (fun _ => h74)
  have h96 := advance_search (n := 4688284293) (s := 9311415648) (p := 165) (r := 1) h95
  have h97 := split_prime (n := 4688284293) (s := 9311415648) (p := 163) (r := 1) (by decide) h96 (fun _ => h73)
  have h98 := advance_search (n := 4688284293) (s := 9311415648) (p := 159) (r := 1) h97
  have h99 := split_prime (n := 4688284293) (s := 9311415648) (p := 157) (r := 1) (by decide) h98 (fun _ => h72)
  have h100 := advance_search (n := 4688284293) (s := 9311415648) (p := 153) (r := 1) h99
  have h101 := split_prime (n := 4688284293) (s := 9311415648) (p := 151) (r := 1) (by decide) h100 (fun _ => h71)
  have h102 := split_prime (n := 4688284293) (s := 9311415648) (p := 149) (r := 1) (by decide) h101 (fun _ => h70)
  have h103 := advance_search (n := 4688284293) (s := 9311415648) (p := 143) (r := 1) h102
  have h104 := split_jump (n := 4688284293) (s := 9311415648) (p := 19) (B := 141) (r := 1) (by decide) (by decide) h103
  have h105 := power 56133 104928 17 5 2 (by decide +kernel)
  have h106 := split_power (n := 56133) (s := 104928) (p := 17) (e := 4) (r := 2) h104 h105
  have h107 := split_power (n := 56133) (s := 104928) (p := 17) (e := 3) (r := 2) h69 h106
  have h108 := split_power (n := 56133) (s := 104928) (p := 17) (e := 2) (r := 2) h68 h107
  have h109 := split_power (n := 56133) (s := 104928) (p := 17) (e := 1) (r := 2) h1 h108
  have h110 := power 1066527 2098560 61 1 1 (by decide +kernel)
  have h111 := power 1066527 2098560 67 1 1 (by decide +kernel)
  have h112 := power 1066527 2098560 71 1 1 (by decide +kernel)
  have h113 := power 1066527 2098560 73 1 1 (by decide +kernel)
  have h114 := scan 1066527 2098560 75 2 (by decide +kernel)
  have h115 := split_prime (n := 1066527) (s := 2098560) (p := 73) (r := 1) (by decide) h114 (fun _ => h113)
  have h116 := split_prime (n := 1066527) (s := 2098560) (p := 71) (r := 1) (by decide) h115 (fun _ => h112)
  have h117 := advance_search (n := 1066527) (s := 2098560) (p := 69) (r := 1) h116
  have h118 := split_prime (n := 1066527) (s := 2098560) (p := 67) (r := 1) (by decide) h117 (fun _ => h111)
  have h119 := advance_search (n := 1066527) (s := 2098560) (p := 63) (r := 1) h118
  have h120 := split_prime (n := 1066527) (s := 2098560) (p := 61) (r := 1) (by decide) h119 (fun _ => h110)
  have h121 := split_jump (n := 1066527) (s := 2098560) (p := 21) (B := 59) (r := 1) (by decide) (by decide) h120
  have h122 := scan 20264013 39977568 21 2 (by decide +kernel)
  have h123 := power 385016247 759678720 79 1 1 (by decide +kernel)
  have h124 := scan 385016247 759678720 81 2 (by decide +kernel)
  have h125 := split_prime (n := 385016247) (s := 759678720) (p := 79) (r := 1) (by decide) h124 (fun _ => h123)
  have h126 := advance_search (n := 385016247) (s := 759678720) (p := 75) (r := 1) h125
  have h127 := split_jump (n := 385016247) (s := 759678720) (p := 21) (B := 73) (r := 1) (by decide) (by decide) h126
  have h128 := power 56133 104928 19 4 2 (by decide +kernel)
  have h129 := split_power (n := 56133) (s := 104928) (p := 19) (e := 3) (r := 2) h127 h128
  have h130 := split_power (n := 56133) (s := 104928) (p := 19) (e := 2) (r := 2) h122 h129
  have h131 := split_power (n := 56133) (s := 104928) (p := 19) (e := 1) (r := 2) h121 h130
  have h132 := power 56133 104928 23 1 2 (by decide +kernel)
  have h133 := scan 1627857 3147840 31 2 (by decide +kernel)
  have h134 := scan 47207853 91392288 31 2 (by decide +kernel)
  have h135 := power 56133 104928 29 3 2 (by decide +kernel)
  have h136 := split_power (n := 56133) (s := 104928) (p := 29) (e := 2) (r := 2) h134 h135
  have h137 := split_power (n := 56133) (s := 104928) (p := 29) (e := 1) (r := 2) h133 h136
  have h138 := scan 56133 104928 31 3 (by decide +kernel)
  have h139 := split_prime (n := 56133) (s := 104928) (p := 29) (r := 2) (by decide) h138 (fun _ => h137)
  have h140 := advance_search (n := 56133) (s := 104928) (p := 25) (r := 2) h139
  have h141 := split_prime (n := 56133) (s := 104928) (p := 23) (r := 2) (by decide) h140 (fun _ => h132)
  have h142 := advance_search (n := 56133) (s := 104928) (p := 21) (r := 2) h141
  have h143 := split_prime (n := 56133) (s := 104928) (p := 19) (r := 2) (by decide) h142 (fun _ => h131)
  have h144 := split_prime (n := 56133) (s := 104928) (p := 17) (r := 2) (by decide) h143 (fun _ => h109)
  have h145 := advance_search (n := 56133) (s := 104928) (p := 15) (r := 2) h144
  have h146 := split_jump (n := 56133) (s := 104928) (p := 13) (B := 13) (r := 2) (by decide) (by decide) h145
  have h147 := scan 617463 1162952 13 3 (by decide +kernel)
  have h148 := power 6792093 12801216 17 1 2 (by decide +kernel)
  have h149 := power 129049767 256024320 127 1 1 (by decide +kernel)
  have h150 := power 129049767 256024320 131 1 1 (by decide +kernel)
  have h151 := power 129049767 256024320 137 1 1 (by decide +kernel)
  have h152 := power 129049767 256024320 139 1 1 (by decide +kernel)
  have h153 := power 129049767 256024320 149 1 1 (by decide +kernel)
  have h154 := power 129049767 256024320 151 1 1 (by decide +kernel)
  have h155 := power 129049767 256024320 157 1 1 (by decide +kernel)
  have h156 := power 129049767 256024320 163 1 1 (by decide +kernel)
  have h157 := power 129049767 256024320 167 1 1 (by decide +kernel)
  have h158 := power 129049767 256024320 173 1 1 (by decide +kernel)
  have h159 := power 129049767 256024320 179 1 1 (by decide +kernel)
  have h160 := power 129049767 256024320 181 1 1 (by decide +kernel)
  have h161 := power 129049767 256024320 191 1 1 (by decide +kernel)
  have h162 := power 129049767 256024320 193 1 1 (by decide +kernel)
  have h163 := power 129049767 256024320 197 1 1 (by decide +kernel)
  have h164 := power 129049767 256024320 199 1 1 (by decide +kernel)
  have h165 := power 129049767 256024320 211 1 1 (by decide +kernel)
  have h166 := scan 129049767 256024320 213 2 (by decide +kernel)
  have h167 := split_prime (n := 129049767) (s := 256024320) (p := 211) (r := 1) (by decide) h166 (fun _ => h165)
  have h168 := advance_search (n := 129049767) (s := 256024320) (p := 201) (r := 1) h167
  have h169 := split_prime (n := 129049767) (s := 256024320) (p := 199) (r := 1) (by decide) h168 (fun _ => h164)
  have h170 := split_prime (n := 129049767) (s := 256024320) (p := 197) (r := 1) (by decide) h169 (fun _ => h163)
  have h171 := advance_search (n := 129049767) (s := 256024320) (p := 195) (r := 1) h170
  have h172 := split_prime (n := 129049767) (s := 256024320) (p := 193) (r := 1) (by decide) h171 (fun _ => h162)
  have h173 := split_prime (n := 129049767) (s := 256024320) (p := 191) (r := 1) (by decide) h172 (fun _ => h161)
  have h174 := advance_search (n := 129049767) (s := 256024320) (p := 183) (r := 1) h173
  have h175 := split_prime (n := 129049767) (s := 256024320) (p := 181) (r := 1) (by decide) h174 (fun _ => h160)
  have h176 := split_prime (n := 129049767) (s := 256024320) (p := 179) (r := 1) (by decide) h175 (fun _ => h159)
  have h177 := advance_search (n := 129049767) (s := 256024320) (p := 175) (r := 1) h176
  have h178 := split_prime (n := 129049767) (s := 256024320) (p := 173) (r := 1) (by decide) h177 (fun _ => h158)
  have h179 := advance_search (n := 129049767) (s := 256024320) (p := 169) (r := 1) h178
  have h180 := split_prime (n := 129049767) (s := 256024320) (p := 167) (r := 1) (by decide) h179 (fun _ => h157)
  have h181 := advance_search (n := 129049767) (s := 256024320) (p := 165) (r := 1) h180
  have h182 := split_prime (n := 129049767) (s := 256024320) (p := 163) (r := 1) (by decide) h181 (fun _ => h156)
  have h183 := advance_search (n := 129049767) (s := 256024320) (p := 159) (r := 1) h182
  have h184 := split_prime (n := 129049767) (s := 256024320) (p := 157) (r := 1) (by decide) h183 (fun _ => h155)
  have h185 := advance_search (n := 129049767) (s := 256024320) (p := 153) (r := 1) h184
  have h186 := split_prime (n := 129049767) (s := 256024320) (p := 151) (r := 1) (by decide) h185 (fun _ => h154)
  have h187 := split_prime (n := 129049767) (s := 256024320) (p := 149) (r := 1) (by decide) h186 (fun _ => h153)
  have h188 := advance_search (n := 129049767) (s := 256024320) (p := 141) (r := 1) h187
  have h189 := split_prime (n := 129049767) (s := 256024320) (p := 139) (r := 1) (by decide) h188 (fun _ => h152)
  have h190 := split_prime (n := 129049767) (s := 256024320) (p := 137) (r := 1) (by decide) h189 (fun _ => h151)
  have h191 := advance_search (n := 129049767) (s := 256024320) (p := 133) (r := 1) h190
  have h192 := split_prime (n := 129049767) (s := 256024320) (p := 131) (r := 1) (by decide) h191 (fun _ => h150)
  have h193 := advance_search (n := 129049767) (s := 256024320) (p := 129) (r := 1) h192
  have h194 := split_prime (n := 129049767) (s := 256024320) (p := 127) (r := 1) (by decide) h193 (fun _ => h149)
  have h195 := advance_search (n := 129049767) (s := 256024320) (p := 125) (r := 1) h194
  have h196 := split_jump (n := 129049767) (s := 256024320) (p := 21) (B := 123) (r := 1) (by decide) (by decide) h195
  have h197 := power 6792093 12801216 19 2 2 (by decide +kernel)
  have h198 := split_power (n := 6792093) (s := 12801216) (p := 19) (e := 1) (r := 2) h196 h197
  have h199 := power 6792093 12801216 23 1 2 (by decide +kernel)
  have h200 := power 6792093 12801216 29 1 2 (by decide +kernel)
  have h201 := scan 210554883 409638912 33 2 (by decide +kernel)
  have h202 := power 6792093 12801216 31 2 2 (by decide +kernel)
  have h203 := split_power (n := 6792093) (s := 12801216) (p := 31) (e := 1) (r := 2) h201 h202
  have h204 := scan 6792093 12801216 33 3 (by decide +kernel)
  have h205 := split_prime (n := 6792093) (s := 12801216) (p := 31) (r := 2) (by decide) h204 (fun _ => h203)
  have h206 := split_prime (n := 6792093) (s := 12801216) (p := 29) (r := 2) (by decide) h205 (fun _ => h200)
  have h207 := advance_search (n := 6792093) (s := 12801216) (p := 25) (r := 2) h206
  have h208 := split_prime (n := 6792093) (s := 12801216) (p := 23) (r := 2) (by decide) h207 (fun _ => h199)
  have h209 := advance_search (n := 6792093) (s := 12801216) (p := 21) (r := 2) h208
  have h210 := split_prime (n := 6792093) (s := 12801216) (p := 19) (r := 2) (by decide) h209 (fun _ => h198)
  have h211 := split_prime (n := 6792093) (s := 12801216) (p := 17) (r := 2) (by decide) h210 (fun _ => h148)
  have h212 := split_jump (n := 6792093) (s := 12801216) (p := 13) (B := 15) (r := 2) (by decide) (by decide) h211
  have h213 := power 74713023 140822120 17 1 2 (by decide +kernel)
  have h214 := power 1419547437 2816442400 127 1 1 (by decide +kernel)
  have h215 := power 1419547437 2816442400 131 1 1 (by decide +kernel)
  have h216 := power 1419547437 2816442400 137 1 1 (by decide +kernel)
  have h217 := power 1419547437 2816442400 139 1 1 (by decide +kernel)
  have h218 := power 1419547437 2816442400 149 1 1 (by decide +kernel)
  have h219 := power 1419547437 2816442400 151 1 1 (by decide +kernel)
  have h220 := power 1419547437 2816442400 157 1 1 (by decide +kernel)
  have h221 := power 1419547437 2816442400 163 1 1 (by decide +kernel)
  have h222 := power 1419547437 2816442400 167 1 1 (by decide +kernel)
  have h223 := power 1419547437 2816442400 173 1 1 (by decide +kernel)
  have h224 := power 1419547437 2816442400 179 1 1 (by decide +kernel)
  have h225 := power 1419547437 2816442400 181 1 1 (by decide +kernel)
  have h226 := power 1419547437 2816442400 191 1 1 (by decide +kernel)
  have h227 := power 1419547437 2816442400 193 1 1 (by decide +kernel)
  have h228 := power 1419547437 2816442400 197 1 1 (by decide +kernel)
  have h229 := power 1419547437 2816442400 199 1 1 (by decide +kernel)
  have h230 := scan 1419547437 2816442400 201 2 (by decide +kernel)
  have h231 := split_prime (n := 1419547437) (s := 2816442400) (p := 199) (r := 1) (by decide) h230 (fun _ => h229)
  have h232 := split_prime (n := 1419547437) (s := 2816442400) (p := 197) (r := 1) (by decide) h231 (fun _ => h228)
  have h233 := advance_search (n := 1419547437) (s := 2816442400) (p := 195) (r := 1) h232
  have h234 := split_prime (n := 1419547437) (s := 2816442400) (p := 193) (r := 1) (by decide) h233 (fun _ => h227)
  have h235 := split_prime (n := 1419547437) (s := 2816442400) (p := 191) (r := 1) (by decide) h234 (fun _ => h226)
  have h236 := advance_search (n := 1419547437) (s := 2816442400) (p := 183) (r := 1) h235
  have h237 := split_prime (n := 1419547437) (s := 2816442400) (p := 181) (r := 1) (by decide) h236 (fun _ => h225)
  have h238 := split_prime (n := 1419547437) (s := 2816442400) (p := 179) (r := 1) (by decide) h237 (fun _ => h224)
  have h239 := advance_search (n := 1419547437) (s := 2816442400) (p := 175) (r := 1) h238
  have h240 := split_prime (n := 1419547437) (s := 2816442400) (p := 173) (r := 1) (by decide) h239 (fun _ => h223)
  have h241 := advance_search (n := 1419547437) (s := 2816442400) (p := 169) (r := 1) h240
  have h242 := split_prime (n := 1419547437) (s := 2816442400) (p := 167) (r := 1) (by decide) h241 (fun _ => h222)
  have h243 := advance_search (n := 1419547437) (s := 2816442400) (p := 165) (r := 1) h242
  have h244 := split_prime (n := 1419547437) (s := 2816442400) (p := 163) (r := 1) (by decide) h243 (fun _ => h221)
  have h245 := advance_search (n := 1419547437) (s := 2816442400) (p := 159) (r := 1) h244
  have h246 := split_prime (n := 1419547437) (s := 2816442400) (p := 157) (r := 1) (by decide) h245 (fun _ => h220)
  have h247 := advance_search (n := 1419547437) (s := 2816442400) (p := 153) (r := 1) h246
  have h248 := split_prime (n := 1419547437) (s := 2816442400) (p := 151) (r := 1) (by decide) h247 (fun _ => h219)
  have h249 := split_prime (n := 1419547437) (s := 2816442400) (p := 149) (r := 1) (by decide) h248 (fun _ => h218)
  have h250 := advance_search (n := 1419547437) (s := 2816442400) (p := 141) (r := 1) h249
  have h251 := split_prime (n := 1419547437) (s := 2816442400) (p := 139) (r := 1) (by decide) h250 (fun _ => h217)
  have h252 := split_prime (n := 1419547437) (s := 2816442400) (p := 137) (r := 1) (by decide) h251 (fun _ => h216)
  have h253 := advance_search (n := 1419547437) (s := 2816442400) (p := 133) (r := 1) h252
  have h254 := split_prime (n := 1419547437) (s := 2816442400) (p := 131) (r := 1) (by decide) h253 (fun _ => h215)
  have h255 := advance_search (n := 1419547437) (s := 2816442400) (p := 129) (r := 1) h254
  have h256 := split_prime (n := 1419547437) (s := 2816442400) (p := 127) (r := 1) (by decide) h255 (fun _ => h214)
  have h257 := advance_search (n := 1419547437) (s := 2816442400) (p := 125) (r := 1) h256
  have h258 := split_jump (n := 1419547437) (s := 2816442400) (p := 21) (B := 123) (r := 1) (by decide) (by decide) h257
  have h259 := power 74713023 140822120 19 2 2 (by decide +kernel)
  have h260 := split_power (n := 74713023) (s := 140822120) (p := 19) (e := 1) (r := 2) h258 h259
  have h261 := scan 1718399529 3379730880 25 2 (by decide +kernel)
  have h262 := power 74713023 140822120 23 2 2 (by decide +kernel)
  have h263 := split_power (n := 74713023) (s := 140822120) (p := 23) (e := 1) (r := 2) h261 h262
  have h264 := scan 2166677667 4224663600 31 2 (by decide +kernel)
  have h265 := power 74713023 140822120 29 2 2 (by decide +kernel)
  have h266 := split_power (n := 74713023) (s := 140822120) (p := 29) (e := 1) (r := 2) h264 h265
  have h267 := power 2316103713 4506307840 37 1 1 (by decide +kernel)
  have h268 := scan 2316103713 4506307840 39 2 (by decide +kernel)
  have h269 := split_prime (n := 2316103713) (s := 4506307840) (p := 37) (r := 1) (by decide) h268 (fun _ => h267)
  have h270 := split_jump (n := 2316103713) (s := 4506307840) (p := 33) (B := 35) (r := 1) (by decide) (by decide) h269
  have h271 := power 74713023 140822120 31 2 2 (by decide +kernel)
  have h272 := split_power (n := 74713023) (s := 140822120) (p := 31) (e := 1) (r := 2) h270 h271
  have h273 := power 74713023 140822120 37 1 2 (by decide +kernel)
  have h274 := scan 74713023 140822120 39 3 (by decide +kernel)
  have h275 := split_prime (n := 74713023) (s := 140822120) (p := 37) (r := 2) (by decide) h274 (fun _ => h273)
  have h276 := advance_search (n := 74713023) (s := 140822120) (p := 33) (r := 2) h275
  have h277 := split_prime (n := 74713023) (s := 140822120) (p := 31) (r := 2) (by decide) h276 (fun _ => h272)
  have h278 := split_prime (n := 74713023) (s := 140822120) (p := 29) (r := 2) (by decide) h277 (fun _ => h266)
  have h279 := advance_search (n := 74713023) (s := 140822120) (p := 25) (r := 2) h278
  have h280 := split_prime (n := 74713023) (s := 140822120) (p := 23) (r := 2) (by decide) h279 (fun _ => h263)
  have h281 := advance_search (n := 74713023) (s := 140822120) (p := 21) (r := 2) h280
  have h282 := split_prime (n := 74713023) (s := 140822120) (p := 19) (r := 2) (by decide) h281 (fun _ => h260)
  have h283 := split_prime (n := 74713023) (s := 140822120) (p := 17) (r := 2) (by decide) h282 (fun _ => h213)
  have h284 := split_jump (n := 74713023) (s := 140822120) (p := 13) (B := 15) (r := 2) (by decide) (by decide) h283
  have h285 := scan 821843253 1549052064 13 3 (by decide +kernel)
  have h286 := power 9040275783 17039581448 17 1 2 (by decide +kernel)
  have h287 := power 9040275783 17039581448 19 1 2 (by decide +kernel)
  have h288 := power 9040275783 17039581448 23 1 2 (by decide +kernel)
  have h289 := scan 9040275783 17039581448 25 3 (by decide +kernel)
  have h290 := split_prime (n := 9040275783) (s := 17039581448) (p := 23) (r := 2) (by decide) h289 (fun _ => h288)
  have h291 := advance_search (n := 9040275783) (s := 17039581448) (p := 21) (r := 2) h290
  have h292 := split_prime (n := 9040275783) (s := 17039581448) (p := 19) (r := 2) (by decide) h291 (fun _ => h287)
  have h293 := split_prime (n := 9040275783) (s := 17039581448) (p := 17) (r := 2) (by decide) h292 (fun _ => h286)
  have h294 := split_jump (n := 9040275783) (s := 17039581448) (p := 13) (B := 15) (r := 2) (by decide) (by decide) h293
  have h295 := power 5103 8744 11 7 3 (by decide +kernel)
  have h296 := split_power (n := 5103) (s := 8744) (p := 11) (e := 6) (r := 3) h294 h295
  have h297 := split_power (n := 5103) (s := 8744) (p := 11) (e := 5) (r := 3) h285 h296
  have h298 := split_power (n := 5103) (s := 8744) (p := 11) (e := 4) (r := 3) h284 h297
  have h299 := split_power (n := 5103) (s := 8744) (p := 11) (e := 3) (r := 3) h212 h298
  have h300 := split_power (n := 5103) (s := 8744) (p := 11) (e := 2) (r := 3) h147 h299
  have h301 := split_power (n := 5103) (s := 8744) (p := 11) (e := 1) (r := 3) h146 h300
  have h302 := scan 66339 122416 15 3 (by decide +kernel)
  have h303 := scan 14660919 28802736 19 2 (by decide +kernel)
  have h304 := power 249235623 491246664 71 1 1 (by decide +kernel)
  have h305 := power 249235623 491246664 73 1 1 (by decide +kernel)
  have h306 := scan 249235623 491246664 75 2 (by decide +kernel)
  have h307 := split_prime (n := 249235623) (s := 491246664) (p := 73) (r := 1) (by decide) h306 (fun _ => h305)
  have h308 := split_prime (n := 249235623) (s := 491246664) (p := 71) (r := 1) (by decide) h307 (fun _ => h304)
  have h309 := advance_search (n := 249235623) (s := 491246664) (p := 69) (r := 1) h308
  have h310 := split_jump (n := 249235623) (s := 491246664) (p := 19) (B := 67) (r := 1) (by decide) (by decide) h309
  have h311 := power 862407 1600152 17 3 2 (by decide +kernel)
  have h312 := split_power (n := 862407) (s := 1600152) (p := 17) (e := 2) (r := 2) h310 h311
  have h313 := split_power (n := 862407) (s := 1600152) (p := 17) (e := 1) (r := 2) h303 h312
  have h314 := power 16385733 32003040 43 1 1 (by decide +kernel)
  have h315 := scan 16385733 32003040 47 2 (by decide +kernel)
  have h316 := advance_search (n := 16385733) (s := 32003040) (p := 45) (r := 1) h315
  have h317 := split_prime (n := 16385733) (s := 32003040) (p := 43) (r := 1) (by decide) h316 (fun _ => h314)
  have h318 := split_jump (n := 16385733) (s := 32003040) (p := 21) (B := 41) (r := 1) (by decide) (by decide) h317
  have h319 := scan 311328927 609657912 21 2 (by decide +kernel)
  have h320 := scan 5915249613 11585100480 21 2 (by decide +kernel)
  have h321 := power 862407 1600152 19 4 2 (by decide +kernel)
  have h322 := split_power (n := 862407) (s := 1600152) (p := 19) (e := 3) (r := 2) h320 h321
  have h323 := split_power (n := 862407) (s := 1600152) (p := 19) (e := 2) (r := 2) h319 h322
  have h324 := split_power (n := 862407) (s := 1600152) (p := 19) (e := 1) (r := 2) h318 h323
  have h325 := power 19835361 38403648 31 1 1 (by decide +kernel)
  have h326 := scan 19835361 38403648 33 2 (by decide +kernel)
  have h327 := split_prime (n := 19835361) (s := 38403648) (p := 31) (r := 1) (by decide) h326 (fun _ => h325)
  have h328 := split_jump (n := 19835361) (s := 38403648) (p := 25) (B := 29) (r := 1) (by decide) (by decide) h327
  have h329 := power 862407 1600152 23 2 2 (by decide +kernel)
  have h330 := split_power (n := 862407) (s := 1600152) (p := 23) (e := 1) (r := 2) h328 h329
  have h331 := power 862407 1600152 29 1 2 (by decide +kernel)
  have h332 := scan 862407 1600152 31 3 (by decide +kernel)
  have h333 := split_prime (n := 862407) (s := 1600152) (p := 29) (r := 2) (by decide) h332 (fun _ => h331)
  have h334 := advance_search (n := 862407) (s := 1600152) (p := 25) (r := 2) h333
  have h335 := split_prime (n := 862407) (s := 1600152) (p := 23) (r := 2) (by decide) h334 (fun _ => h330)
  have h336 := advance_search (n := 862407) (s := 1600152) (p := 21) (r := 2) h335
  have h337 := split_prime (n := 862407) (s := 1600152) (p := 19) (r := 2) (by decide) h336 (fun _ => h324)
  have h338 := split_prime (n := 862407) (s := 1600152) (p := 17) (r := 2) (by decide) h337 (fun _ => h313)
  have h339 := advance_search (n := 862407) (s := 1600152) (p := 15) (r := 2) h338
  have h340 := scan 11211291 20810720 15 3 (by decide +kernel)
  have h341 := power 145746783 270548104 17 1 2 (by decide +kernel)
  have h342 := scan 2769188877 5410962080 21 2 (by decide +kernel)
  have h343 := power 145746783 270548104 19 2 2 (by decide +kernel)
  have h344 := split_power (n := 145746783) (s := 270548104) (p := 19) (e := 1) (r := 2) h342 h343
  have h345 := power 145746783 270548104 23 1 2 (by decide +kernel)
  have h346 := power 145746783 270548104 29 1 2 (by decide +kernel)
  have h347 := scan 145746783 270548104 31 3 (by decide +kernel)
  have h348 := split_prime (n := 145746783) (s := 270548104) (p := 29) (r := 2) (by decide) h347 (fun _ => h346)
  have h349 := advance_search (n := 145746783) (s := 270548104) (p := 25) (r := 2) h348
  have h350 := split_prime (n := 145746783) (s := 270548104) (p := 23) (r := 2) (by decide) h349 (fun _ => h345)
  have h351 := advance_search (n := 145746783) (s := 270548104) (p := 21) (r := 2) h350
  have h352 := split_prime (n := 145746783) (s := 270548104) (p := 19) (r := 2) (by decide) h351 (fun _ => h344)
  have h353 := split_prime (n := 145746783) (s := 270548104) (p := 17) (r := 2) (by decide) h352 (fun _ => h341)
  have h354 := advance_search (n := 145746783) (s := 270548104) (p := 15) (r := 2) h353
  have h355 := scan 1894708179 3517134096 15 3 (by decide +kernel)
  have h356 := power 24631206327 45722751992 17 1 2 (by decide +kernel)
  have h357 := power 24631206327 45722751992 19 1 2 (by decide +kernel)
  have h358 := scan 24631206327 45722751992 21 3 (by decide +kernel)
  have h359 := split_prime (n := 24631206327) (s := 45722751992) (p := 19) (r := 2) (by decide) h358 (fun _ => h357)
  have h360 := split_prime (n := 24631206327) (s := 45722751992) (p := 17) (r := 2) (by decide) h359 (fun _ => h356)
  have h361 := advance_search (n := 24631206327) (s := 45722751992) (p := 15) (r := 2) h360
  have h362 := power 5103 8744 13 7 3 (by decide +kernel)
  have h363 := split_power (n := 5103) (s := 8744) (p := 13) (e := 6) (r := 3) h361 h362
  have h364 := split_power (n := 5103) (s := 8744) (p := 13) (e := 5) (r := 3) h355 h363
  have h365 := split_power (n := 5103) (s := 8744) (p := 13) (e := 4) (r := 3) h354 h364
  have h366 := split_power (n := 5103) (s := 8744) (p := 13) (e := 3) (r := 3) h340 h365
  have h367 := split_power (n := 5103) (s := 8744) (p := 13) (e := 2) (r := 3) h339 h366
  have h368 := split_power (n := 5103) (s := 8744) (p := 13) (e := 1) (r := 3) h302 h367
  have h369 := scan 86751 157392 19 3 (by decide +kernel)
  have h370 := scan 644473179 1288515840 25 1 (by decide +kernel)
  have h371 := power 28020573 53688160 23 2 1 (by decide +kernel)
  have h372 := split_power (n := 28020573) (s := 53688160) (p := 23) (e := 1) (r := 1) h370 h371
  have h373 := scan 28020573 53688160 25 2 (by decide +kernel)
  have h374 := split_prime (n := 28020573) (s := 53688160) (p := 23) (r := 1) (by decide) h373 (fun _ => h372)
  have h375 := split_jump (n := 28020573) (s := 53688160) (p := 21) (B := 21) (r := 1) (by decide) (by decide) h374
  have h376 := scan 532390887 1022759448 21 2 (by decide +kernel)
  have h377 := power 1474767 2684408 19 3 2 (by decide +kernel)
  have h378 := split_power (n := 1474767) (s := 2684408) (p := 19) (e := 2) (r := 2) h376 h377
  have h379 := split_power (n := 1474767) (s := 2684408) (p := 19) (e := 1) (r := 2) h375 h378
  have h380 := power 1474767 2684408 23 1 2 (by decide +kernel)
  have h381 := scan 1474767 2684408 25 3 (by decide +kernel)
  have h382 := split_prime (n := 1474767) (s := 2684408) (p := 23) (r := 2) (by decide) h381 (fun _ => h380)
  have h383 := advance_search (n := 1474767) (s := 2684408) (p := 21) (r := 2) h382
  have h384 := split_prime (n := 1474767) (s := 2684408) (p := 19) (r := 2) (by decide) h383 (fun _ => h379)
  have h385 := scan 25071039 45643680 19 3 (by decide +kernel)
  have h386 := power 426207663 775951304 19 1 2 (by decide +kernel)
  have h387 := scan 426207663 775951304 21 3 (by decide +kernel)
  have h388 := split_prime (n := 426207663) (s := 775951304) (p := 19) (r := 2) (by decide) h387 (fun _ => h386)
  have h389 := power 5103 8744 17 5 3 (by decide +kernel)
  have h390 := split_power (n := 5103) (s := 8744) (p := 17) (e := 4) (r := 3) h388 h389
  have h391 := split_power (n := 5103) (s := 8744) (p := 17) (e := 3) (r := 3) h385 h390
  have h392 := split_power (n := 5103) (s := 8744) (p := 17) (e := 2) (r := 3) h384 h391
  have h393 := split_power (n := 5103) (s := 8744) (p := 17) (e := 1) (r := 3) h369 h392
  have h394 := scan 96957 174880 21 3 (by decide +kernel)
  have h395 := scan 1842183 3331464 21 3 (by decide +kernel)
  have h396 := scan 35001477 63306560 21 3 (by decide +kernel)
  have h397 := power 5103 8744 19 4 3 (by decide +kernel)
  have h398 := split_power (n := 5103) (s := 8744) (p := 19) (e := 3) (r := 3) h396 h397
  have h399 := split_power (n := 5103) (s := 8744) (p := 19) (e := 2) (r := 3) h395 h398
  have h400 := split_power (n := 5103) (s := 8744) (p := 19) (e := 1) (r := 3) h394 h399
  have h401 := scan 5103 8744 21 4 (by decide +kernel)
  have h402 := split_prime (n := 5103) (s := 8744) (p := 19) (r := 3) (by decide) h401 (fun _ => h400)
  have h403 := split_prime (n := 5103) (s := 8744) (p := 17) (r := 3) (by decide) h402 (fun _ => h393)
  have h404 := advance_search (n := 5103) (s := 8744) (p := 15) (r := 3) h403
  have h405 := split_prime (n := 5103) (s := 8744) (p := 13) (r := 3) (by decide) h404 (fun _ => h368)
  have h406 := split_prime (n := 5103) (s := 8744) (p := 11) (r := 3) (by decide) h405 (fun _ => h301)
  have h407 := advance_search (n := 5103) (s := 8744) (p := 9) (r := 3) h406
  have h408 := scan 392931 747612 13 3 (by decide +kernel)
  have h409 := scan 4322241 8286033 13 3 (by decide +kernel)
  have h410 := scan 47544651 91208664 13 3 (by decide +kernel)
  have h411 := power 522991161 1003357605 29 1 2 (by decide +kernel)
  have h412 := power 522991161 1003357605 31 1 2 (by decide +kernel)
  have h413 := power 522991161 1003357605 37 1 2 (by decide +kernel)
  have h414 := power 522991161 1003357605 41 1 2 (by decide +kernel)
  have h415 := scan 522991161 1003357605 43 3 (by decide +kernel)
  have h416 := split_prime (n := 522991161) (s := 1003357605) (p := 41) (r := 2) (by decide) h415 (fun _ => h414)
  have h417 := advance_search (n := 522991161) (s := 1003357605) (p := 39) (r := 2) h416
  have h418 := split_prime (n := 522991161) (s := 1003357605) (p := 37) (r := 2) (by decide) h417 (fun _ => h413)
  have h419 := advance_search (n := 522991161) (s := 1003357605) (p := 33) (r := 2) h418
  have h420 := split_prime (n := 522991161) (s := 1003357605) (p := 31) (r := 2) (by decide) h419 (fun _ => h412)
  have h421 := split_prime (n := 522991161) (s := 1003357605) (p := 29) (r := 2) (by decide) h420 (fun _ => h411)
  have h422 := advance_search (n := 522991161) (s := 1003357605) (p := 25) (r := 2) h421
  have h423 := split_jump (n := 522991161) (s := 1003357605) (p := 13) (B := 23) (r := 2) (by decide) (by decide) h422
  have h424 := power 35721 62301 11 5 3 (by decide +kernel)
  have h425 := split_power (n := 35721) (s := 62301) (p := 11) (e := 4) (r := 3) h423 h424
  have h426 := split_power (n := 35721) (s := 62301) (p := 11) (e := 3) (r := 3) h410 h425
  have h427 := split_power (n := 35721) (s := 62301) (p := 11) (e := 2) (r := 3) h409 h426
  have h428 := split_power (n := 35721) (s := 62301) (p := 11) (e := 1) (r := 3) h408 h427
  have h429 := scan 464373 872214 15 3 (by decide +kernel)
  have h430 := power 6036849 11401083 17 1 2 (by decide +kernel)
  have h431 := power 6036849 11401083 19 1 2 (by decide +kernel)
  have h432 := power 6036849 11401083 23 1 2 (by decide +kernel)
  have h433 := power 6036849 11401083 29 1 2 (by decide +kernel)
  have h434 := power 6036849 11401083 31 1 2 (by decide +kernel)
  have h435 := scan 6036849 11401083 33 3 (by decide +kernel)
  have h436 := split_prime (n := 6036849) (s := 11401083) (p := 31) (r := 2) (by decide) h435 (fun _ => h434)
  have h437 := split_prime (n := 6036849) (s := 11401083) (p := 29) (r := 2) (by decide) h436 (fun _ => h433)
  have h438 := advance_search (n := 6036849) (s := 11401083) (p := 25) (r := 2) h437
  have h439 := split_prime (n := 6036849) (s := 11401083) (p := 23) (r := 2) (by decide) h438 (fun _ => h432)
  have h440 := advance_search (n := 6036849) (s := 11401083) (p := 21) (r := 2) h439
  have h441 := split_prime (n := 6036849) (s := 11401083) (p := 19) (r := 2) (by decide) h440 (fun _ => h431)
  have h442 := split_prime (n := 6036849) (s := 11401083) (p := 17) (r := 2) (by decide) h441 (fun _ => h430)
  have h443 := split_jump (n := 6036849) (s := 11401083) (p := 15) (B := 15) (r := 2) (by decide) (by decide) h442
  have h444 := scan 78479037 148276380 15 3 (by decide +kernel)
  have h445 := power 1020227481 1927655241 19 1 2 (by decide +kernel)
  have h446 := power 1020227481 1927655241 23 1 2 (by decide +kernel)
  have h447 := power 1020227481 1927655241 29 1 2 (by decide +kernel)
  have h448 := power 1020227481 1927655241 31 1 2 (by decide +kernel)
  have h449 := scan 1020227481 1927655241 33 3 (by decide +kernel)
  have h450 := split_prime (n := 1020227481) (s := 1927655241) (p := 31) (r := 2) (by decide) h449 (fun _ => h448)
  have h451 := split_prime (n := 1020227481) (s := 1927655241) (p := 29) (r := 2) (by decide) h450 (fun _ => h447)
  have h452 := advance_search (n := 1020227481) (s := 1927655241) (p := 25) (r := 2) h451
  have h453 := split_prime (n := 1020227481) (s := 1927655241) (p := 23) (r := 2) (by decide) h452 (fun _ => h446)
  have h454 := advance_search (n := 1020227481) (s := 1927655241) (p := 21) (r := 2) h453
  have h455 := split_prime (n := 1020227481) (s := 1927655241) (p := 19) (r := 2) (by decide) h454 (fun _ => h445)
  have h456 := split_jump (n := 1020227481) (s := 1927655241) (p := 15) (B := 17) (r := 2) (by decide) (by decide) h455
  have h457 := power 35721 62301 13 5 3 (by decide +kernel)
  have h458 := split_power (n := 35721) (s := 62301) (p := 13) (e := 4) (r := 3) h456 h457
  have h459 := split_power (n := 35721) (s := 62301) (p := 13) (e := 3) (r := 3) h444 h458
  have h460 := split_power (n := 35721) (s := 62301) (p := 13) (e := 2) (r := 3) h443 h459
  have h461 := split_power (n := 35721) (s := 62301) (p := 13) (e := 1) (r := 3) h429 h460
  have h462 := scan 607257 1121418 19 3 (by decide +kernel)
  have h463 := scan 10323369 19126407 19 3 (by decide +kernel)
  have h464 := power 35721 62301 17 3 3 (by decide +kernel)
  have h465 := split_power (n := 35721) (s := 62301) (p := 17) (e := 2) (r := 3) h463 h464
  have h466 := split_power (n := 35721) (s := 62301) (p := 17) (e := 1) (r := 3) h462 h465
  have h467 := scan 35721 62301 19 4 (by decide +kernel)
  have h468 := split_prime (n := 35721) (s := 62301) (p := 17) (r := 3) (by decide) h467 (fun _ => h466)
  have h469 := advance_search (n := 35721) (s := 62301) (p := 15) (r := 3) h468
  have h470 := split_prime (n := 35721) (s := 62301) (p := 13) (r := 3) (by decide) h469 (fun _ => h461)
  have h471 := split_prime (n := 35721) (s := 62301) (p := 11) (r := 3) (by decide) h470 (fun _ => h428)
  have h472 := advance_search (n := 35721) (s := 62301) (p := 9) (r := 3) h471
  have h473 := power 2750517 5246400 23 1 2 (by decide +kernel)
  have h474 := power 2750517 5246400 29 1 2 (by decide +kernel)
  have h475 := power 85266027 167884800 67 1 1 (by decide +kernel)
  have h476 := power 85266027 167884800 71 1 1 (by decide +kernel)
  have h477 := power 85266027 167884800 73 1 1 (by decide +kernel)
  have h478 := scan 85266027 167884800 75 2 (by decide +kernel)
  have h479 := split_prime (n := 85266027) (s := 167884800) (p := 73) (r := 1) (by decide) h478 (fun _ => h477)
  have h480 := split_prime (n := 85266027) (s := 167884800) (p := 71) (r := 1) (by decide) h479 (fun _ => h476)
  have h481 := advance_search (n := 85266027) (s := 167884800) (p := 69) (r := 1) h480
  have h482 := split_prime (n := 85266027) (s := 167884800) (p := 67) (r := 1) (by decide) h481 (fun _ => h475)
  have h483 := advance_search (n := 85266027) (s := 167884800) (p := 65) (r := 1) h482
  have h484 := split_jump (n := 85266027) (s := 167884800) (p := 33) (B := 63) (r := 1) (by decide) (by decide) h483
  have h485 := power 2750517 5246400 31 2 2 (by decide +kernel)
  have h486 := split_power (n := 2750517) (s := 5246400) (p := 31) (e := 1) (r := 2) h484 h485
  have h487 := scan 101769129 199363200 39 2 (by decide +kernel)
  have h488 := power 2750517 5246400 37 2 2 (by decide +kernel)
  have h489 := split_power (n := 2750517) (s := 5246400) (p := 37) (e := 1) (r := 2) h487 h488
  have h490 := power 2750517 5246400 41 1 2 (by decide +kernel)
  have h491 := scan 2750517 5246400 43 3 (by decide +kernel)
  have h492 := split_prime (n := 2750517) (s := 5246400) (p := 41) (r := 2) (by decide) h491 (fun _ => h490)
  have h493 := advance_search (n := 2750517) (s := 5246400) (p := 39) (r := 2) h492
  have h494 := split_prime (n := 2750517) (s := 5246400) (p := 37) (r := 2) (by decide) h493 (fun _ => h489)
  have h495 := advance_search (n := 2750517) (s := 5246400) (p := 33) (r := 2) h494
  have h496 := split_prime (n := 2750517) (s := 5246400) (p := 31) (r := 2) (by decide) h495 (fun _ => h486)
  have h497 := split_prime (n := 2750517) (s := 5246400) (p := 29) (r := 2) (by decide) h496 (fun _ => h474)
  have h498 := advance_search (n := 2750517) (s := 5246400) (p := 25) (r := 2) h497
  have h499 := split_prime (n := 2750517) (s := 5246400) (p := 23) (r := 2) (by decide) h498 (fun _ => h473)
  have h500 := advance_search (n := 2750517) (s := 5246400) (p := 21) (r := 2) h499
  have h501 := split_jump (n := 2750517) (s := 5246400) (p := 13) (B := 19) (r := 2) (by decide) (by decide) h500
  have h502 := scan 30255687 58147600 13 3 (by decide +kernel)
  have h503 := power 332812557 640060800 29 1 2 (by decide +kernel)
  have h504 := power 10317189267 20481945600 137 1 1 (by decide +kernel)
  have h505 := power 10317189267 20481945600 139 1 1 (by decide +kernel)
  have h506 := power 10317189267 20481945600 149 1 1 (by decide +kernel)
  have h507 := power 10317189267 20481945600 151 1 1 (by decide +kernel)
  have h508 := power 10317189267 20481945600 157 1 1 (by decide +kernel)
  have h509 := power 10317189267 20481945600 163 1 1 (by decide +kernel)
  have h510 := power 10317189267 20481945600 167 1 1 (by decide +kernel)
  have h511 := power 10317189267 20481945600 173 1 1 (by decide +kernel)
  have h512 := power 10317189267 20481945600 179 1 1 (by decide +kernel)
  have h513 := power 10317189267 20481945600 181 1 1 (by decide +kernel)
  have h514 := power 10317189267 20481945600 191 1 1 (by decide +kernel)
  have h515 := power 10317189267 20481945600 193 1 1 (by decide +kernel)
  have h516 := power 10317189267 20481945600 197 1 1 (by decide +kernel)
  have h517 := power 10317189267 20481945600 199 1 1 (by decide +kernel)
  have h518 := scan 10317189267 20481945600 201 2 (by decide +kernel)
  have h519 := split_prime (n := 10317189267) (s := 20481945600) (p := 199) (r := 1) (by decide) h518 (fun _ => h517)
  have h520 := split_prime (n := 10317189267) (s := 20481945600) (p := 197) (r := 1) (by decide) h519 (fun _ => h516)
  have h521 := advance_search (n := 10317189267) (s := 20481945600) (p := 195) (r := 1) h520
  have h522 := split_prime (n := 10317189267) (s := 20481945600) (p := 193) (r := 1) (by decide) h521 (fun _ => h515)
  have h523 := split_prime (n := 10317189267) (s := 20481945600) (p := 191) (r := 1) (by decide) h522 (fun _ => h514)
  have h524 := advance_search (n := 10317189267) (s := 20481945600) (p := 183) (r := 1) h523
  have h525 := split_prime (n := 10317189267) (s := 20481945600) (p := 181) (r := 1) (by decide) h524 (fun _ => h513)
  have h526 := split_prime (n := 10317189267) (s := 20481945600) (p := 179) (r := 1) (by decide) h525 (fun _ => h512)
  have h527 := advance_search (n := 10317189267) (s := 20481945600) (p := 175) (r := 1) h526
  have h528 := split_prime (n := 10317189267) (s := 20481945600) (p := 173) (r := 1) (by decide) h527 (fun _ => h511)
  have h529 := advance_search (n := 10317189267) (s := 20481945600) (p := 169) (r := 1) h528
  have h530 := split_prime (n := 10317189267) (s := 20481945600) (p := 167) (r := 1) (by decide) h529 (fun _ => h510)
  have h531 := advance_search (n := 10317189267) (s := 20481945600) (p := 165) (r := 1) h530
  have h532 := split_prime (n := 10317189267) (s := 20481945600) (p := 163) (r := 1) (by decide) h531 (fun _ => h509)
  have h533 := advance_search (n := 10317189267) (s := 20481945600) (p := 159) (r := 1) h532
  have h534 := split_prime (n := 10317189267) (s := 20481945600) (p := 157) (r := 1) (by decide) h533 (fun _ => h508)
  have h535 := advance_search (n := 10317189267) (s := 20481945600) (p := 153) (r := 1) h534
  have h536 := split_prime (n := 10317189267) (s := 20481945600) (p := 151) (r := 1) (by decide) h535 (fun _ => h507)
  have h537 := split_prime (n := 10317189267) (s := 20481945600) (p := 149) (r := 1) (by decide) h536 (fun _ => h506)
  have h538 := advance_search (n := 10317189267) (s := 20481945600) (p := 141) (r := 1) h537
  have h539 := split_prime (n := 10317189267) (s := 20481945600) (p := 139) (r := 1) (by decide) h538 (fun _ => h505)
  have h540 := split_prime (n := 10317189267) (s := 20481945600) (p := 137) (r := 1) (by decide) h539 (fun _ => h504)
  have h541 := advance_search (n := 10317189267) (s := 20481945600) (p := 135) (r := 1) h540
  have h542 := split_jump (n := 10317189267) (s := 20481945600) (p := 33) (B := 133) (r := 1) (by decide) (by decide) h541
  have h543 := power 332812557 640060800 31 2 2 (by decide +kernel)
  have h544 := split_power (n := 332812557) (s := 640060800) (p := 31) (e := 1) (r := 2) h542 h543
  have h545 := power 332812557 640060800 37 1 2 (by decide +kernel)
  have h546 := power 332812557 640060800 41 1 2 (by decide +kernel)
  have h547 := scan 332812557 640060800 43 3 (by decide +kernel)
  have h548 := split_prime (n := 332812557) (s := 640060800) (p := 41) (r := 2) (by decide) h547 (fun _ => h546)
  have h549 := advance_search (n := 332812557) (s := 640060800) (p := 39) (r := 2) h548
  have h550 := split_prime (n := 332812557) (s := 640060800) (p := 37) (r := 2) (by decide) h549 (fun _ => h545)
  have h551 := advance_search (n := 332812557) (s := 640060800) (p := 33) (r := 2) h550
  have h552 := split_prime (n := 332812557) (s := 640060800) (p := 31) (r := 2) (by decide) h551 (fun _ => h544)
  have h553 := split_prime (n := 332812557) (s := 640060800) (p := 29) (r := 2) (by decide) h552 (fun _ => h503)
  have h554 := advance_search (n := 332812557) (s := 640060800) (p := 27) (r := 2) h553
  have h555 := split_jump (n := 332812557) (s := 640060800) (p := 13) (B := 25) (r := 2) (by decide) (by decide) h554
  have h556 := power 3660938127 7041106000 29 1 2 (by decide +kernel)
  have h557 := power 3660938127 7041106000 31 1 2 (by decide +kernel)
  have h558 := power 3660938127 7041106000 37 1 2 (by decide +kernel)
  have h559 := power 3660938127 7041106000 41 1 2 (by decide +kernel)
  have h560 := power 3660938127 7041106000 43 1 2 (by decide +kernel)
  have h561 := power 3660938127 7041106000 47 1 2 (by decide +kernel)
  have h562 := scan 3660938127 7041106000 49 3 (by decide +kernel)
  have h563 := split_prime (n := 3660938127) (s := 7041106000) (p := 47) (r := 2) (by decide) h562 (fun _ => h561)
  have h564 := advance_search (n := 3660938127) (s := 7041106000) (p := 45) (r := 2) h563
  have h565 := split_prime (n := 3660938127) (s := 7041106000) (p := 43) (r := 2) (by decide) h564 (fun _ => h560)
  have h566 := split_prime (n := 3660938127) (s := 7041106000) (p := 41) (r := 2) (by decide) h565 (fun _ => h559)
  have h567 := advance_search (n := 3660938127) (s := 7041106000) (p := 39) (r := 2) h566
  have h568 := split_prime (n := 3660938127) (s := 7041106000) (p := 37) (r := 2) (by decide) h567 (fun _ => h558)
  have h569 := advance_search (n := 3660938127) (s := 7041106000) (p := 33) (r := 2) h568
  have h570 := split_prime (n := 3660938127) (s := 7041106000) (p := 31) (r := 2) (by decide) h569 (fun _ => h557)
  have h571 := split_prime (n := 3660938127) (s := 7041106000) (p := 29) (r := 2) (by decide) h570 (fun _ => h556)
  have h572 := advance_search (n := 3660938127) (s := 7041106000) (p := 27) (r := 2) h571
  have h573 := split_jump (n := 3660938127) (s := 7041106000) (p := 13) (B := 25) (r := 2) (by decide) (by decide) h572
  have h574 := power 250047 437200 11 5 3 (by decide +kernel)
  have h575 := split_power (n := 250047) (s := 437200) (p := 11) (e := 4) (r := 3) h573 h574
  have h576 := split_power (n := 250047) (s := 437200) (p := 11) (e := 3) (r := 3) h555 h575
  have h577 := split_power (n := 250047) (s := 437200) (p := 11) (e := 2) (r := 3) h502 h576
  have h578 := split_power (n := 250047) (s := 437200) (p := 11) (e := 1) (r := 3) h501 h577
  have h579 := scan 3250611 6120800 15 3 (by decide +kernel)
  have h580 := power 802900917 1600152000 293 1 1 (by decide +kernel)
  have h581 := power 802900917 1600152000 307 1 1 (by decide +kernel)
  have h582 := power 802900917 1600152000 311 1 1 (by decide +kernel)
  have h583 := power 802900917 1600152000 313 1 1 (by decide +kernel)
  have h584 := power 802900917 1600152000 317 1 1 (by decide +kernel)
  have h585 := power 802900917 1600152000 331 1 1 (by decide +kernel)
  have h586 := power 802900917 1600152000 337 1 1 (by decide +kernel)
  have h587 := power 802900917 1600152000 347 1 1 (by decide +kernel)
  have h588 := power 802900917 1600152000 349 1 1 (by decide +kernel)
  have h589 := power 802900917 1600152000 353 1 1 (by decide +kernel)
  have h590 := power 802900917 1600152000 359 1 1 (by decide +kernel)
  have h591 := power 802900917 1600152000 367 1 1 (by decide +kernel)
  have h592 := power 802900917 1600152000 373 1 1 (by decide +kernel)
  have h593 := power 802900917 1600152000 379 1 1 (by decide +kernel)
  have h594 := power 802900917 1600152000 383 1 1 (by decide +kernel)
  have h595 := power 802900917 1600152000 389 1 1 (by decide +kernel)
  have h596 := power 802900917 1600152000 397 1 1 (by decide +kernel)
  have h597 := power 802900917 1600152000 401 1 1 (by decide +kernel)
  have h598 := power 802900917 1600152000 409 1 1 (by decide +kernel)
  have h599 := power 802900917 1600152000 419 1 1 (by decide +kernel)
  have h600 := power 802900917 1600152000 421 1 1 (by decide +kernel)
  have h601 := power 802900917 1600152000 431 1 1 (by decide +kernel)
  have h602 := power 802900917 1600152000 433 1 1 (by decide +kernel)
  have h603 := power 802900917 1600152000 439 1 1 (by decide +kernel)
  have h604 := power 802900917 1600152000 443 1 1 (by decide +kernel)
  have h605 := power 802900917 1600152000 449 1 1 (by decide +kernel)
  have h606 := power 802900917 1600152000 457 1 1 (by decide +kernel)
  have h607 := power 802900917 1600152000 461 1 1 (by decide +kernel)
  have h608 := power 802900917 1600152000 463 1 1 (by decide +kernel)
  have h609 := power 802900917 1600152000 467 1 1 (by decide +kernel)
  have h610 := power 802900917 1600152000 479 1 1 (by decide +kernel)
  have h611 := power 802900917 1600152000 487 1 1 (by decide +kernel)
  have h612 := power 802900917 1600152000 491 1 1 (by decide +kernel)
  have h613 := power 802900917 1600152000 499 1 1 (by decide +kernel)
  have h614 := power 802900917 1600152000 503 1 1 (by decide +kernel)
  have h615 := power 802900917 1600152000 509 1 1 (by decide +kernel)
  have h616 := power 802900917 1600152000 521 1 1 (by decide +kernel)
  have h617 := power 802900917 1600152000 523 1 1 (by decide +kernel)
  have h618 := power 802900917 1600152000 541 1 1 (by decide +kernel)
  have h619 := power 802900917 1600152000 547 1 1 (by decide +kernel)
  have h620 := power 802900917 1600152000 557 1 1 (by decide +kernel)
  have h621 := power 802900917 1600152000 563 1 1 (by decide +kernel)
  have h622 := power 802900917 1600152000 569 1 1 (by decide +kernel)
  have h623 := power 802900917 1600152000 571 1 1 (by decide +kernel)
  have h624 := power 802900917 1600152000 577 1 1 (by decide +kernel)
  have h625 := power 802900917 1600152000 587 1 1 (by decide +kernel)
  have h626 := power 802900917 1600152000 593 1 1 (by decide +kernel)
  have h627 := power 802900917 1600152000 599 1 1 (by decide +kernel)
  have h628 := power 802900917 1600152000 601 1 1 (by decide +kernel)
  have h629 := power 802900917 1600152000 607 1 1 (by decide +kernel)
  have h630 := power 802900917 1600152000 613 1 1 (by decide +kernel)
  have h631 := power 802900917 1600152000 617 1 1 (by decide +kernel)
  have h632 := power 802900917 1600152000 619 1 1 (by decide +kernel)
  have h633 := power 802900917 1600152000 631 1 1 (by decide +kernel)
  have h634 := power 802900917 1600152000 641 1 1 (by decide +kernel)
  have h635 := power 802900917 1600152000 643 1 1 (by decide +kernel)
  have h636 := power 802900917 1600152000 647 1 1 (by decide +kernel)
  have h637 := power 802900917 1600152000 653 1 1 (by decide +kernel)
  have h638 := power 802900917 1600152000 659 1 1 (by decide +kernel)
  have h639 := power 802900917 1600152000 661 1 1 (by decide +kernel)
  have h640 := scan 802900917 1600152000 673 2 (by decide +kernel)
  have h641 := advance_search (n := 802900917) (s := 1600152000) (p := 663) (r := 1) h640
  have h642 := split_prime (n := 802900917) (s := 1600152000) (p := 661) (r := 1) (by decide) h641 (fun _ => h639)
  have h643 := split_prime (n := 802900917) (s := 1600152000) (p := 659) (r := 1) (by decide) h642 (fun _ => h638)
  have h644 := advance_search (n := 802900917) (s := 1600152000) (p := 655) (r := 1) h643
  have h645 := split_prime (n := 802900917) (s := 1600152000) (p := 653) (r := 1) (by decide) h644 (fun _ => h637)
  have h646 := advance_search (n := 802900917) (s := 1600152000) (p := 649) (r := 1) h645
  have h647 := split_prime (n := 802900917) (s := 1600152000) (p := 647) (r := 1) (by decide) h646 (fun _ => h636)
  have h648 := advance_search (n := 802900917) (s := 1600152000) (p := 645) (r := 1) h647
  have h649 := split_prime (n := 802900917) (s := 1600152000) (p := 643) (r := 1) (by decide) h648 (fun _ => h635)
  have h650 := split_prime (n := 802900917) (s := 1600152000) (p := 641) (r := 1) (by decide) h649 (fun _ => h634)
  have h651 := advance_search (n := 802900917) (s := 1600152000) (p := 633) (r := 1) h650
  have h652 := split_prime (n := 802900917) (s := 1600152000) (p := 631) (r := 1) (by decide) h651 (fun _ => h633)
  have h653 := advance_search (n := 802900917) (s := 1600152000) (p := 621) (r := 1) h652
  have h654 := split_prime (n := 802900917) (s := 1600152000) (p := 619) (r := 1) (by decide) h653 (fun _ => h632)
  have h655 := split_prime (n := 802900917) (s := 1600152000) (p := 617) (r := 1) (by decide) h654 (fun _ => h631)
  have h656 := advance_search (n := 802900917) (s := 1600152000) (p := 615) (r := 1) h655
  have h657 := split_prime (n := 802900917) (s := 1600152000) (p := 613) (r := 1) (by decide) h656 (fun _ => h630)
  have h658 := advance_search (n := 802900917) (s := 1600152000) (p := 609) (r := 1) h657
  have h659 := split_prime (n := 802900917) (s := 1600152000) (p := 607) (r := 1) (by decide) h658 (fun _ => h629)
  have h660 := advance_search (n := 802900917) (s := 1600152000) (p := 603) (r := 1) h659
  have h661 := split_prime (n := 802900917) (s := 1600152000) (p := 601) (r := 1) (by decide) h660 (fun _ => h628)
  have h662 := split_prime (n := 802900917) (s := 1600152000) (p := 599) (r := 1) (by decide) h661 (fun _ => h627)
  have h663 := advance_search (n := 802900917) (s := 1600152000) (p := 595) (r := 1) h662
  have h664 := split_prime (n := 802900917) (s := 1600152000) (p := 593) (r := 1) (by decide) h663 (fun _ => h626)
  have h665 := advance_search (n := 802900917) (s := 1600152000) (p := 589) (r := 1) h664
  have h666 := split_prime (n := 802900917) (s := 1600152000) (p := 587) (r := 1) (by decide) h665 (fun _ => h625)
  have h667 := advance_search (n := 802900917) (s := 1600152000) (p := 579) (r := 1) h666
  have h668 := split_prime (n := 802900917) (s := 1600152000) (p := 577) (r := 1) (by decide) h667 (fun _ => h624)
  have h669 := advance_search (n := 802900917) (s := 1600152000) (p := 573) (r := 1) h668
  have h670 := split_prime (n := 802900917) (s := 1600152000) (p := 571) (r := 1) (by decide) h669 (fun _ => h623)
  have h671 := split_prime (n := 802900917) (s := 1600152000) (p := 569) (r := 1) (by decide) h670 (fun _ => h622)
  have h672 := advance_search (n := 802900917) (s := 1600152000) (p := 565) (r := 1) h671
  have h673 := split_prime (n := 802900917) (s := 1600152000) (p := 563) (r := 1) (by decide) h672 (fun _ => h621)
  have h674 := advance_search (n := 802900917) (s := 1600152000) (p := 559) (r := 1) h673
  have h675 := split_prime (n := 802900917) (s := 1600152000) (p := 557) (r := 1) (by decide) h674 (fun _ => h620)
  have h676 := advance_search (n := 802900917) (s := 1600152000) (p := 549) (r := 1) h675
  have h677 := split_prime (n := 802900917) (s := 1600152000) (p := 547) (r := 1) (by decide) h676 (fun _ => h619)
  have h678 := advance_search (n := 802900917) (s := 1600152000) (p := 543) (r := 1) h677
  have h679 := split_prime (n := 802900917) (s := 1600152000) (p := 541) (r := 1) (by decide) h678 (fun _ => h618)
  have h680 := advance_search (n := 802900917) (s := 1600152000) (p := 525) (r := 1) h679
  have h681 := split_prime (n := 802900917) (s := 1600152000) (p := 523) (r := 1) (by decide) h680 (fun _ => h617)
  have h682 := split_prime (n := 802900917) (s := 1600152000) (p := 521) (r := 1) (by decide) h681 (fun _ => h616)
  have h683 := advance_search (n := 802900917) (s := 1600152000) (p := 511) (r := 1) h682
  have h684 := split_prime (n := 802900917) (s := 1600152000) (p := 509) (r := 1) (by decide) h683 (fun _ => h615)
  have h685 := advance_search (n := 802900917) (s := 1600152000) (p := 505) (r := 1) h684
  have h686 := split_prime (n := 802900917) (s := 1600152000) (p := 503) (r := 1) (by decide) h685 (fun _ => h614)
  have h687 := advance_search (n := 802900917) (s := 1600152000) (p := 501) (r := 1) h686
  have h688 := split_prime (n := 802900917) (s := 1600152000) (p := 499) (r := 1) (by decide) h687 (fun _ => h613)
  have h689 := advance_search (n := 802900917) (s := 1600152000) (p := 493) (r := 1) h688
  have h690 := split_prime (n := 802900917) (s := 1600152000) (p := 491) (r := 1) (by decide) h689 (fun _ => h612)
  have h691 := advance_search (n := 802900917) (s := 1600152000) (p := 489) (r := 1) h690
  have h692 := split_prime (n := 802900917) (s := 1600152000) (p := 487) (r := 1) (by decide) h691 (fun _ => h611)
  have h693 := advance_search (n := 802900917) (s := 1600152000) (p := 481) (r := 1) h692
  have h694 := split_prime (n := 802900917) (s := 1600152000) (p := 479) (r := 1) (by decide) h693 (fun _ => h610)
  have h695 := advance_search (n := 802900917) (s := 1600152000) (p := 469) (r := 1) h694
  have h696 := split_prime (n := 802900917) (s := 1600152000) (p := 467) (r := 1) (by decide) h695 (fun _ => h609)
  have h697 := advance_search (n := 802900917) (s := 1600152000) (p := 465) (r := 1) h696
  have h698 := split_prime (n := 802900917) (s := 1600152000) (p := 463) (r := 1) (by decide) h697 (fun _ => h608)
  have h699 := split_prime (n := 802900917) (s := 1600152000) (p := 461) (r := 1) (by decide) h698 (fun _ => h607)
  have h700 := advance_search (n := 802900917) (s := 1600152000) (p := 459) (r := 1) h699
  have h701 := split_prime (n := 802900917) (s := 1600152000) (p := 457) (r := 1) (by decide) h700 (fun _ => h606)
  have h702 := advance_search (n := 802900917) (s := 1600152000) (p := 451) (r := 1) h701
  have h703 := split_prime (n := 802900917) (s := 1600152000) (p := 449) (r := 1) (by decide) h702 (fun _ => h605)
  have h704 := advance_search (n := 802900917) (s := 1600152000) (p := 445) (r := 1) h703
  have h705 := split_prime (n := 802900917) (s := 1600152000) (p := 443) (r := 1) (by decide) h704 (fun _ => h604)
  have h706 := advance_search (n := 802900917) (s := 1600152000) (p := 441) (r := 1) h705
  have h707 := split_prime (n := 802900917) (s := 1600152000) (p := 439) (r := 1) (by decide) h706 (fun _ => h603)
  have h708 := advance_search (n := 802900917) (s := 1600152000) (p := 435) (r := 1) h707
  have h709 := split_prime (n := 802900917) (s := 1600152000) (p := 433) (r := 1) (by decide) h708 (fun _ => h602)
  have h710 := split_prime (n := 802900917) (s := 1600152000) (p := 431) (r := 1) (by decide) h709 (fun _ => h601)
  have h711 := advance_search (n := 802900917) (s := 1600152000) (p := 423) (r := 1) h710
  have h712 := split_prime (n := 802900917) (s := 1600152000) (p := 421) (r := 1) (by decide) h711 (fun _ => h600)
  have h713 := split_prime (n := 802900917) (s := 1600152000) (p := 419) (r := 1) (by decide) h712 (fun _ => h599)
  have h714 := advance_search (n := 802900917) (s := 1600152000) (p := 411) (r := 1) h713
  have h715 := split_prime (n := 802900917) (s := 1600152000) (p := 409) (r := 1) (by decide) h714 (fun _ => h598)
  have h716 := advance_search (n := 802900917) (s := 1600152000) (p := 403) (r := 1) h715
  have h717 := split_prime (n := 802900917) (s := 1600152000) (p := 401) (r := 1) (by decide) h716 (fun _ => h597)
  have h718 := advance_search (n := 802900917) (s := 1600152000) (p := 399) (r := 1) h717
  have h719 := split_prime (n := 802900917) (s := 1600152000) (p := 397) (r := 1) (by decide) h718 (fun _ => h596)
  have h720 := advance_search (n := 802900917) (s := 1600152000) (p := 391) (r := 1) h719
  have h721 := split_prime (n := 802900917) (s := 1600152000) (p := 389) (r := 1) (by decide) h720 (fun _ => h595)
  have h722 := advance_search (n := 802900917) (s := 1600152000) (p := 385) (r := 1) h721
  have h723 := split_prime (n := 802900917) (s := 1600152000) (p := 383) (r := 1) (by decide) h722 (fun _ => h594)
  have h724 := advance_search (n := 802900917) (s := 1600152000) (p := 381) (r := 1) h723
  have h725 := split_prime (n := 802900917) (s := 1600152000) (p := 379) (r := 1) (by decide) h724 (fun _ => h593)
  have h726 := advance_search (n := 802900917) (s := 1600152000) (p := 375) (r := 1) h725
  have h727 := split_prime (n := 802900917) (s := 1600152000) (p := 373) (r := 1) (by decide) h726 (fun _ => h592)
  have h728 := advance_search (n := 802900917) (s := 1600152000) (p := 369) (r := 1) h727
  have h729 := split_prime (n := 802900917) (s := 1600152000) (p := 367) (r := 1) (by decide) h728 (fun _ => h591)
  have h730 := advance_search (n := 802900917) (s := 1600152000) (p := 361) (r := 1) h729
  have h731 := split_prime (n := 802900917) (s := 1600152000) (p := 359) (r := 1) (by decide) h730 (fun _ => h590)
  have h732 := advance_search (n := 802900917) (s := 1600152000) (p := 355) (r := 1) h731
  have h733 := split_prime (n := 802900917) (s := 1600152000) (p := 353) (r := 1) (by decide) h732 (fun _ => h589)
  have h734 := advance_search (n := 802900917) (s := 1600152000) (p := 351) (r := 1) h733
  have h735 := split_prime (n := 802900917) (s := 1600152000) (p := 349) (r := 1) (by decide) h734 (fun _ => h588)
  have h736 := split_prime (n := 802900917) (s := 1600152000) (p := 347) (r := 1) (by decide) h735 (fun _ => h587)
  have h737 := advance_search (n := 802900917) (s := 1600152000) (p := 339) (r := 1) h736
  have h738 := split_prime (n := 802900917) (s := 1600152000) (p := 337) (r := 1) (by decide) h737 (fun _ => h586)
  have h739 := advance_search (n := 802900917) (s := 1600152000) (p := 333) (r := 1) h738
  have h740 := split_prime (n := 802900917) (s := 1600152000) (p := 331) (r := 1) (by decide) h739 (fun _ => h585)
  have h741 := advance_search (n := 802900917) (s := 1600152000) (p := 319) (r := 1) h740
  have h742 := split_prime (n := 802900917) (s := 1600152000) (p := 317) (r := 1) (by decide) h741 (fun _ => h584)
  have h743 := advance_search (n := 802900917) (s := 1600152000) (p := 315) (r := 1) h742
  have h744 := split_prime (n := 802900917) (s := 1600152000) (p := 313) (r := 1) (by decide) h743 (fun _ => h583)
  have h745 := split_prime (n := 802900917) (s := 1600152000) (p := 311) (r := 1) (by decide) h744 (fun _ => h582)
  have h746 := advance_search (n := 802900917) (s := 1600152000) (p := 309) (r := 1) h745
  have h747 := split_prime (n := 802900917) (s := 1600152000) (p := 307) (r := 1) (by decide) h746 (fun _ => h581)
  have h748 := advance_search (n := 802900917) (s := 1600152000) (p := 295) (r := 1) h747
  have h749 := split_prime (n := 802900917) (s := 1600152000) (p := 293) (r := 1) (by decide) h748 (fun _ => h580)
  have h750 := advance_search (n := 802900917) (s := 1600152000) (p := 285) (r := 1) h749
  have h751 := split_jump (n := 802900917) (s := 1600152000) (p := 21) (B := 283) (r := 1) (by decide) (by decide) h750
  have h752 := power 42257943 80007600 19 2 2 (by decide +kernel)
  have h753 := split_power (n := 42257943) (s := 80007600) (p := 19) (e := 1) (r := 2) h751 h752
  have h754 := power 42257943 80007600 23 1 2 (by decide +kernel)
  have h755 := power 42257943 80007600 29 1 2 (by decide +kernel)
  have h756 := scan 1309996233 2560243200 33 2 (by decide +kernel)
  have h757 := power 42257943 80007600 31 2 2 (by decide +kernel)
  have h758 := split_power (n := 42257943) (s := 80007600) (p := 31) (e := 1) (r := 2) h756 h757
  have h759 := power 42257943 80007600 37 1 2 (by decide +kernel)
  have h760 := power 42257943 80007600 41 1 2 (by decide +kernel)
  have h761 := scan 42257943 80007600 43 3 (by decide +kernel)
  have h762 := split_prime (n := 42257943) (s := 80007600) (p := 41) (r := 2) (by decide) h761 (fun _ => h760)
  have h763 := advance_search (n := 42257943) (s := 80007600) (p := 39) (r := 2) h762
  have h764 := split_prime (n := 42257943) (s := 80007600) (p := 37) (r := 2) (by decide) h763 (fun _ => h759)
  have h765 := advance_search (n := 42257943) (s := 80007600) (p := 33) (r := 2) h764
  have h766 := split_prime (n := 42257943) (s := 80007600) (p := 31) (r := 2) (by decide) h765 (fun _ => h758)
  have h767 := split_prime (n := 42257943) (s := 80007600) (p := 29) (r := 2) (by decide) h766 (fun _ => h755)
  have h768 := advance_search (n := 42257943) (s := 80007600) (p := 25) (r := 2) h767
  have h769 := split_prime (n := 42257943) (s := 80007600) (p := 23) (r := 2) (by decide) h768 (fun _ => h754)
  have h770 := advance_search (n := 42257943) (s := 80007600) (p := 21) (r := 2) h769
  have h771 := split_prime (n := 42257943) (s := 80007600) (p := 19) (r := 2) (by decide) h770 (fun _ => h753)
  have h772 := split_jump (n := 42257943) (s := 80007600) (p := 15) (B := 17) (r := 2) (by decide) (by decide) h771
  have h773 := scan 549353259 1040536000 15 3 (by decide +kernel)
  have h774 := power 7141592367 13527405200 19 1 2 (by decide +kernel)
  have h775 := power 7141592367 13527405200 23 1 2 (by decide +kernel)
  have h776 := power 7141592367 13527405200 29 1 2 (by decide +kernel)
  have h777 := power 7141592367 13527405200 31 1 2 (by decide +kernel)
  have h778 := scan 7141592367 13527405200 33 3 (by decide +kernel)
  have h779 := split_prime (n := 7141592367) (s := 13527405200) (p := 31) (r := 2) (by decide) h778 (fun _ => h777)
  have h780 := split_prime (n := 7141592367) (s := 13527405200) (p := 29) (r := 2) (by decide) h779 (fun _ => h776)
  have h781 := advance_search (n := 7141592367) (s := 13527405200) (p := 25) (r := 2) h780
  have h782 := split_prime (n := 7141592367) (s := 13527405200) (p := 23) (r := 2) (by decide) h781 (fun _ => h775)
  have h783 := advance_search (n := 7141592367) (s := 13527405200) (p := 21) (r := 2) h782
  have h784 := split_prime (n := 7141592367) (s := 13527405200) (p := 19) (r := 2) (by decide) h783 (fun _ => h774)
  have h785 := split_jump (n := 7141592367) (s := 13527405200) (p := 15) (B := 17) (r := 2) (by decide) (by decide) h784
  have h786 := power 250047 437200 13 5 3 (by decide +kernel)
  have h787 := split_power (n := 250047) (s := 437200) (p := 13) (e := 4) (r := 3) h785 h786
  have h788 := split_power (n := 250047) (s := 437200) (p := 13) (e := 3) (r := 3) h773 h787
  have h789 := split_power (n := 250047) (s := 437200) (p := 13) (e := 2) (r := 3) h772 h788
  have h790 := split_power (n := 250047) (s := 437200) (p := 13) (e := 1) (r := 3) h579 h789
  have h791 := scan 4250799 7869600 19 3 (by decide +kernel)
  have h792 := power 1373008077 2684408000 47 1 1 (by decide +kernel)
  have h793 := scan 1373008077 2684408000 49 2 (by decide +kernel)
  have h794 := split_prime (n := 1373008077) (s := 2684408000) (p := 47) (r := 1) (by decide) h793 (fun _ => h792)
  have h795 := advance_search (n := 1373008077) (s := 2684408000) (p := 45) (r := 1) h794
  have h796 := split_jump (n := 1373008077) (s := 2684408000) (p := 21) (B := 43) (r := 1) (by decide) (by decide) h795
  have h797 := power 72263583 134220400 19 2 2 (by decide +kernel)
  have h798 := split_power (n := 72263583) (s := 134220400) (p := 19) (e := 1) (r := 2) h796 h797
  have h799 := scan 1662062409 3221289600 25 2 (by decide +kernel)
  have h800 := power 72263583 134220400 23 2 2 (by decide +kernel)
  have h801 := split_power (n := 72263583) (s := 134220400) (p := 23) (e := 1) (r := 2) h799 h800
  have h802 := power 72263583 134220400 29 1 2 (by decide +kernel)
  have h803 := scan 72263583 134220400 31 3 (by decide +kernel)
  have h804 := split_prime (n := 72263583) (s := 134220400) (p := 29) (r := 2) (by decide) h803 (fun _ => h802)
  have h805 := advance_search (n := 72263583) (s := 134220400) (p := 25) (r := 2) h804
  have h806 := split_prime (n := 72263583) (s := 134220400) (p := 23) (r := 2) (by decide) h805 (fun _ => h801)
  have h807 := advance_search (n := 72263583) (s := 134220400) (p := 21) (r := 2) h806
  have h808 := split_prime (n := 72263583) (s := 134220400) (p := 19) (r := 2) (by decide) h807 (fun _ => h798)
  have h809 := scan 1228480911 2282184000 19 3 (by decide +kernel)
  have h810 := power 20884175487 38797565200 19 1 2 (by decide +kernel)
  have h811 := scan 20884175487 38797565200 21 3 (by decide +kernel)
  have h812 := split_prime (n := 20884175487) (s := 38797565200) (p := 19) (r := 2) (by decide) h811 (fun _ => h810)
  have h813 := power 250047 437200 17 5 3 (by decide +kernel)
  have h814 := split_power (n := 250047) (s := 437200) (p := 17) (e := 4) (r := 3) h812 h813
  have h815 := split_power (n := 250047) (s := 437200) (p := 17) (e := 3) (r := 3) h809 h814
  have h816 := split_power (n := 250047) (s := 437200) (p := 17) (e := 2) (r := 3) h808 h815
  have h817 := split_power (n := 250047) (s := 437200) (p := 17) (e := 1) (r := 3) h791 h816
  have h818 := scan 109270539 209856000 25 2 (by decide +kernel)
  have h819 := power 4750893 8744000 23 2 2 (by decide +kernel)
  have h820 := split_power (n := 4750893) (s := 8744000) (p := 23) (e := 1) (r := 2) h818 h819
  have h821 := scan 4750893 8744000 25 3 (by decide +kernel)
  have h822 := split_prime (n := 4750893) (s := 8744000) (p := 23) (r := 2) (by decide) h821 (fun _ => h820)
  have h823 := advance_search (n := 4750893) (s := 8744000) (p := 21) (r := 2) h822
  have h824 := power 90266967 166573200 23 1 2 (by decide +kernel)
  have h825 := scan 90266967 166573200 25 3 (by decide +kernel)
  have h826 := split_prime (n := 90266967) (s := 166573200) (p := 23) (r := 2) (by decide) h825 (fun _ => h824)
  have h827 := advance_search (n := 90266967) (s := 166573200) (p := 21) (r := 2) h826
  have h828 := power 1715072373 3165328000 23 1 2 (by decide +kernel)
  have h829 := scan 1715072373 3165328000 25 3 (by decide +kernel)
  have h830 := split_prime (n := 1715072373) (s := 3165328000) (p := 23) (r := 2) (by decide) h829 (fun _ => h828)
  have h831 := advance_search (n := 1715072373) (s := 3165328000) (p := 21) (r := 2) h830
  have h832 := power 250047 437200 19 4 3 (by decide +kernel)
  have h833 := split_power (n := 250047) (s := 437200) (p := 19) (e := 3) (r := 3) h831 h832
  have h834 := split_power (n := 250047) (s := 437200) (p := 19) (e := 2) (r := 3) h827 h833
  have h835 := split_power (n := 250047) (s := 437200) (p := 19) (e := 1) (r := 3) h823 h834
  have h836 := scan 5751081 10492800 25 3 (by decide +kernel)
  have h837 := power 250047 437200 23 2 3 (by decide +kernel)
  have h838 := split_power (n := 250047) (s := 437200) (p := 23) (e := 1) (r := 3) h836 h837
  have h839 := scan 250047 437200 25 4 (by decide +kernel)
  have h840 := split_prime (n := 250047) (s := 437200) (p := 23) (r := 3) (by decide) h839 (fun _ => h838)
  have h841 := advance_search (n := 250047) (s := 437200) (p := 21) (r := 3) h840
  have h842 := split_prime (n := 250047) (s := 437200) (p := 19) (r := 3) (by decide) h841 (fun _ => h835)
  have h843 := split_prime (n := 250047) (s := 437200) (p := 17) (r := 3) (by decide) h842 (fun _ => h817)
  have h844 := advance_search (n := 250047) (s := 437200) (p := 15) (r := 3) h843
  have h845 := split_prime (n := 250047) (s := 437200) (p := 13) (r := 3) (by decide) h844 (fun _ => h790)
  have h846 := split_prime (n := 250047) (s := 437200) (p := 11) (r := 3) (by decide) h845 (fun _ => h578)
  have h847 := advance_search (n := 250047) (s := 437200) (p := 9) (r := 3) h846
  have h848 := power 19253619 36737916 23 1 2 (by decide +kernel)
  have h849 := power 19253619 36737916 29 1 2 (by decide +kernel)
  have h850 := power 596862189 1175613312 67 1 1 (by decide +kernel)
  have h851 := power 596862189 1175613312 71 1 1 (by decide +kernel)
  have h852 := power 596862189 1175613312 73 1 1 (by decide +kernel)
  have h853 := scan 596862189 1175613312 75 2 (by decide +kernel)
  have h854 := split_prime (n := 596862189) (s := 1175613312) (p := 73) (r := 1) (by decide) h853 (fun _ => h852)
  have h855 := split_prime (n := 596862189) (s := 1175613312) (p := 71) (r := 1) (by decide) h854 (fun _ => h851)
  have h856 := advance_search (n := 596862189) (s := 1175613312) (p := 69) (r := 1) h855
  have h857 := split_prime (n := 596862189) (s := 1175613312) (p := 67) (r := 1) (by decide) h856 (fun _ => h850)
  have h858 := advance_search (n := 596862189) (s := 1175613312) (p := 65) (r := 1) h857
  have h859 := split_jump (n := 596862189) (s := 1175613312) (p := 33) (B := 63) (r := 1) (by decide) (by decide) h858
  have h860 := power 19253619 36737916 31 2 2 (by decide +kernel)
  have h861 := split_power (n := 19253619) (s := 36737916) (p := 31) (e := 1) (r := 2) h859 h860
  have h862 := power 19253619 36737916 37 1 2 (by decide +kernel)
  have h863 := power 19253619 36737916 41 1 2 (by decide +kernel)
  have h864 := scan 19253619 36737916 43 3 (by decide +kernel)
  have h865 := split_prime (n := 19253619) (s := 36737916) (p := 41) (r := 2) (by decide) h864 (fun _ => h863)
  have h866 := advance_search (n := 19253619) (s := 36737916) (p := 39) (r := 2) h865
  have h867 := split_prime (n := 19253619) (s := 36737916) (p := 37) (r := 2) (by decide) h866 (fun _ => h862)
  have h868 := advance_search (n := 19253619) (s := 36737916) (p := 33) (r := 2) h867
  have h869 := split_prime (n := 19253619) (s := 36737916) (p := 31) (r := 2) (by decide) h868 (fun _ => h861)
  have h870 := split_prime (n := 19253619) (s := 36737916) (p := 29) (r := 2) (by decide) h869 (fun _ => h849)
  have h871 := advance_search (n := 19253619) (s := 36737916) (p := 25) (r := 2) h870
  have h872 := split_prime (n := 19253619) (s := 36737916) (p := 23) (r := 2) (by decide) h871 (fun _ => h848)
  have h873 := advance_search (n := 19253619) (s := 36737916) (p := 21) (r := 2) h872
  have h874 := split_jump (n := 19253619) (s := 36737916) (p := 13) (B := 19) (r := 2) (by decide) (by decide) h873
  have h875 := scan 211789809 407178569 13 3 (by decide +kernel)
  have h876 := scan 2329687899 4482025752 13 3 (by decide +kernel)
  have h877 := power 1750329 3061493 11 4 3 (by decide +kernel)
  have h878 := split_power (n := 1750329) (s := 3061493) (p := 11) (e := 3) (r := 3) h876 h877
  have h879 := split_power (n := 1750329) (s := 3061493) (p := 11) (e := 2) (r := 3) h875 h878
  have h880 := split_power (n := 1750329) (s := 3061493) (p := 11) (e := 1) (r := 3) h874 h879
  have h881 := scan 22754277 42860902 15 3 (by decide +kernel)
  have h882 := power 295805601 560253219 19 1 2 (by decide +kernel)
  have h883 := power 295805601 560253219 23 1 2 (by decide +kernel)
  have h884 := power 295805601 560253219 29 1 2 (by decide +kernel)
  have h885 := scan 9169973631 17928103008 33 2 (by decide +kernel)
  have h886 := power 295805601 560253219 31 2 2 (by decide +kernel)
  have h887 := split_power (n := 295805601) (s := 560253219) (p := 31) (e := 1) (r := 2) h885 h886
  have h888 := power 295805601 560253219 37 1 2 (by decide +kernel)
  have h889 := scan 295805601 560253219 39 3 (by decide +kernel)
  have h890 := split_prime (n := 295805601) (s := 560253219) (p := 37) (r := 2) (by decide) h889 (fun _ => h888)
  have h891 := advance_search (n := 295805601) (s := 560253219) (p := 33) (r := 2) h890
  have h892 := split_prime (n := 295805601) (s := 560253219) (p := 31) (r := 2) (by decide) h891 (fun _ => h887)
  have h893 := split_prime (n := 295805601) (s := 560253219) (p := 29) (r := 2) (by decide) h892 (fun _ => h884)
  have h894 := advance_search (n := 295805601) (s := 560253219) (p := 25) (r := 2) h893
  have h895 := split_prime (n := 295805601) (s := 560253219) (p := 23) (r := 2) (by decide) h894 (fun _ => h883)
  have h896 := advance_search (n := 295805601) (s := 560253219) (p := 21) (r := 2) h895
  have h897 := split_prime (n := 295805601) (s := 560253219) (p := 19) (r := 2) (by decide) h896 (fun _ => h882)
  have h898 := split_jump (n := 295805601) (s := 560253219) (p := 15) (B := 17) (r := 2) (by decide) (by decide) h897
  have h899 := scan 3845472813 7286353340 15 3 (by decide +kernel)
  have h900 := power 49991146569 94725654913 19 1 2 (by decide +kernel)
  have h901 := power 49991146569 94725654913 23 1 2 (by decide +kernel)
  have h902 := power 49991146569 94725654913 29 1 2 (by decide +kernel)
  have h903 := scan 49991146569 94725654913 31 3 (by decide +kernel)
  have h904 := split_prime (n := 49991146569) (s := 94725654913) (p := 29) (r := 2) (by decide) h903 (fun _ => h902)
  have h905 := advance_search (n := 49991146569) (s := 94725654913) (p := 25) (r := 2) h904
  have h906 := split_prime (n := 49991146569) (s := 94725654913) (p := 23) (r := 2) (by decide) h905 (fun _ => h901)
  have h907 := advance_search (n := 49991146569) (s := 94725654913) (p := 21) (r := 2) h906
  have h908 := split_prime (n := 49991146569) (s := 94725654913) (p := 19) (r := 2) (by decide) h907 (fun _ => h900)
  have h909 := split_jump (n := 49991146569) (s := 94725654913) (p := 15) (B := 17) (r := 2) (by decide) (by decide) h908
  have h910 := power 1750329 3061493 13 5 3 (by decide +kernel)
  have h911 := split_power (n := 1750329) (s := 3061493) (p := 13) (e := 4) (r := 3) h909 h910
  have h912 := split_power (n := 1750329) (s := 3061493) (p := 13) (e := 3) (r := 3) h899 h911
  have h913 := split_power (n := 1750329) (s := 3061493) (p := 13) (e := 2) (r := 3) h898 h912
  have h914 := split_power (n := 1750329) (s := 3061493) (p := 13) (e := 1) (r := 3) h881 h913
  have h915 := scan 29755593 55106874 19 3 (by decide +kernel)
  have h916 := scan 9611056539 18797567020 21 2 (by decide +kernel)
  have h917 := power 505845081 939878351 19 2 2 (by decide +kernel)
  have h918 := split_power (n := 505845081) (s := 939878351) (p := 19) (e := 1) (r := 2) h916 h917
  have h919 := power 505845081 939878351 23 1 2 (by decide +kernel)
  have h920 := power 505845081 939878351 29 1 2 (by decide +kernel)
  have h921 := scan 505845081 939878351 31 3 (by decide +kernel)
  have h922 := split_prime (n := 505845081) (s := 939878351) (p := 29) (r := 2) (by decide) h921 (fun _ => h920)
  have h923 := advance_search (n := 505845081) (s := 939878351) (p := 25) (r := 2) h922
  have h924 := split_prime (n := 505845081) (s := 939878351) (p := 23) (r := 2) (by decide) h923 (fun _ => h919)
  have h925 := advance_search (n := 505845081) (s := 939878351) (p := 21) (r := 2) h924
  have h926 := split_prime (n := 505845081) (s := 939878351) (p := 19) (r := 2) (by decide) h925 (fun _ => h918)
  have h927 := power 1750329 3061493 17 3 3 (by decide +kernel)
  have h928 := split_power (n := 1750329) (s := 3061493) (p := 17) (e := 2) (r := 3) h926 h927
  have h929 := split_power (n := 1750329) (s := 3061493) (p := 17) (e := 1) (r := 3) h915 h928
  have h930 := scan 764893773 1469516640 25 2 (by decide +kernel)
  have h931 := power 33256251 61229860 23 2 2 (by decide +kernel)
  have h932 := split_power (n := 33256251) (s := 61229860) (p := 23) (e := 1) (r := 2) h930 h931
  have h933 := scan 33256251 61229860 25 3 (by decide +kernel)
  have h934 := split_prime (n := 33256251) (s := 61229860) (p := 23) (r := 2) (by decide) h933 (fun _ => h932)
  have h935 := advance_search (n := 33256251) (s := 61229860) (p := 21) (r := 2) h934
  have h936 := scan 631868769 1166428833 21 3 (by decide +kernel)
  have h937 := scan 12005506611 22165209320 21 3 (by decide +kernel)
  have h938 := power 1750329 3061493 19 4 3 (by decide +kernel)
  have h939 := split_power (n := 1750329) (s := 3061493) (p := 19) (e := 3) (r := 3) h937 h938
  have h940 := split_power (n := 1750329) (s := 3061493) (p := 19) (e := 2) (r := 3) h936 h939
  have h941 := split_power (n := 1750329) (s := 3061493) (p := 19) (e := 1) (r := 3) h935 h940
  have h942 := scan 1750329 3061493 21 4 (by decide +kernel)
  have h943 := split_prime (n := 1750329) (s := 3061493) (p := 19) (r := 3) (by decide) h942 (fun _ => h941)
  have h944 := split_prime (n := 1750329) (s := 3061493) (p := 17) (r := 3) (by decide) h943 (fun _ => h929)
  have h945 := advance_search (n := 1750329) (s := 3061493) (p := 15) (r := 3) h944
  have h946 := split_prime (n := 1750329) (s := 3061493) (p := 13) (r := 3) (by decide) h945 (fun _ => h914)
  have h947 := split_prime (n := 1750329) (s := 3061493) (p := 11) (r := 3) (by decide) h946 (fun _ => h880)
  have h948 := advance_search (n := 1750329) (s := 3061493) (p := 9) (r := 3) h947
  have h949 := power 12252303 21431544 11 1 3 (by decide +kernel)
  have h950 := power 12252303 21431544 13 1 3 (by decide +kernel)
  have h951 := scan 12252303 21431544 15 4 (by decide +kernel)
  have h952 := split_prime (n := 12252303) (s := 21431544) (p := 13) (r := 3) (by decide) h951 (fun _ => h950)
  have h953 := split_prime (n := 12252303) (s := 21431544) (p := 11) (r := 3) (by decide) h952 (fun _ => h949)
  have h954 := advance_search (n := 12252303) (s := 21431544) (p := 9) (r := 3) h953
  have h955 := power 943427331 1800262812 23 1 2 (by decide +kernel)
  have h956 := power 943427331 1800262812 29 1 2 (by decide +kernel)
  have h957 := power 943427331 1800262812 31 1 2 (by decide +kernel)
  have h958 := scan 943427331 1800262812 33 3 (by decide +kernel)
  have h959 := split_prime (n := 943427331) (s := 1800262812) (p := 31) (r := 2) (by decide) h958 (fun _ => h957)
  have h960 := split_prime (n := 943427331) (s := 1800262812) (p := 29) (r := 2) (by decide) h959 (fun _ => h956)
  have h961 := advance_search (n := 943427331) (s := 1800262812) (p := 25) (r := 2) h960
  have h962 := split_prime (n := 943427331) (s := 1800262812) (p := 23) (r := 2) (by decide) h961 (fun _ => h955)
  have h963 := advance_search (n := 943427331) (s := 1800262812) (p := 21) (r := 2) h962
  have h964 := split_jump (n := 943427331) (s := 1800262812) (p := 13) (B := 19) (r := 2) (by decide) (by decide) h963
  have h965 := power 85766121 150021901 11 2 3 (by decide +kernel)
  have h966 := split_power (n := 85766121) (s := 150021901) (p := 11) (e := 1) (r := 3) h964 h965
  have h967 := scan 1114959573 2100306614 15 3 (by decide +kernel)
  have h968 := power 14494474449 27454007883 19 1 2 (by decide +kernel)
  have h969 := power 14494474449 27454007883 23 1 2 (by decide +kernel)
  have h970 := scan 14494474449 27454007883 25 3 (by decide +kernel)
  have h971 := split_prime (n := 14494474449) (s := 27454007883) (p := 23) (r := 2) (by decide) h970 (fun _ => h969)
  have h972 := advance_search (n := 14494474449) (s := 27454007883) (p := 21) (r := 2) h971
  have h973 := split_prime (n := 14494474449) (s := 27454007883) (p := 19) (r := 2) (by decide) h972 (fun _ => h968)
  have h974 := split_jump (n := 14494474449) (s := 27454007883) (p := 15) (B := 17) (r := 2) (by decide) (by decide) h973
  have h975 := power 85766121 150021901 13 3 3 (by decide +kernel)
  have h976 := split_power (n := 85766121) (s := 150021901) (p := 13) (e := 2) (r := 3) h974 h975
  have h977 := split_power (n := 85766121) (s := 150021901) (p := 13) (e := 1) (r := 3) h967 h976
  have h978 := power 85766121 150021901 17 1 3 (by decide +kernel)
  have h979 := scan 1629556299 3000438020 21 3 (by decide +kernel)
  have h980 := power 85766121 150021901 19 2 3 (by decide +kernel)
  have h981 := split_power (n := 85766121) (s := 150021901) (p := 19) (e := 1) (r := 3) h979 h980
  have h982 := scan 85766121 150021901 21 4 (by decide +kernel)
  have h983 := split_prime (n := 85766121) (s := 150021901) (p := 19) (r := 3) (by decide) h982 (fun _ => h981)
  have h984 := split_prime (n := 85766121) (s := 150021901) (p := 17) (r := 3) (by decide) h983 (fun _ => h978)
  have h985 := advance_search (n := 85766121) (s := 150021901) (p := 15) (r := 3) h984
  have h986 := split_prime (n := 85766121) (s := 150021901) (p := 13) (r := 3) (by decide) h985 (fun _ => h977)
  have h987 := split_prime (n := 85766121) (s := 150021901) (p := 11) (r := 3) (by decide) h986 (fun _ => h966)
  have h988 := advance_search (n := 85766121) (s := 150021901) (p := 9) (r := 3) h987
  have h989 := power 600362847 1050154400 11 1 3 (by decide +kernel)
  have h990 := power 600362847 1050154400 13 1 3 (by decide +kernel)
  have h991 := power 600362847 1050154400 17 1 3 (by decide +kernel)
  have h992 := power 600362847 1050154400 19 1 3 (by decide +kernel)
  have h993 := scan 600362847 1050154400 21 4 (by decide +kernel)
  have h994 := split_prime (n := 600362847) (s := 1050154400) (p := 19) (r := 3) (by decide) h993 (fun _ => h992)
  have h995 := split_prime (n := 600362847) (s := 1050154400) (p := 17) (r := 3) (by decide) h994 (fun _ => h991)
  have h996 := advance_search (n := 600362847) (s := 1050154400) (p := 15) (r := 3) h995
  have h997 := split_prime (n := 600362847) (s := 1050154400) (p := 13) (r := 3) (by decide) h996 (fun _ => h990)
  have h998 := split_prime (n := 600362847) (s := 1050154400) (p := 11) (r := 3) (by decide) h997 (fun _ => h989)
  have h999 := advance_search (n := 600362847) (s := 1050154400) (p := 9) (r := 3) h998
  have h1000 := power 729 1093 7 8 4 (by decide +kernel)
  have h1001 := split_power (n := 729) (s := 1093) (p := 7) (e := 7) (r := 4) h999 h1000
  have h1002 := split_power (n := 729) (s := 1093) (p := 7) (e := 6) (r := 4) h988 h1001
  have h1003 := split_power (n := 729) (s := 1093) (p := 7) (e := 5) (r := 4) h954 h1002
  have h1004 := split_power (n := 729) (s := 1093) (p := 7) (e := 4) (r := 4) h948 h1003
  have h1005 := split_power (n := 729) (s := 1093) (p := 7) (e := 3) (r := 4) h847 h1004
  have h1006 := split_power (n := 729) (s := 1093) (p := 7) (e := 2) (r := 4) h472 h1005
  have h1007 := split_power (n := 729) (s := 1093) (p := 7) (e := 1) (r := 4) h407 h1006
  have h1008 := scan 104247 183624 15 3 (by decide +kernel)
  have h1009 := scan 1355211 2400228 15 3 (by decide +kernel)
  have h1010 := scan 17617743 31216080 15 3 (by decide +kernel)
  have h1011 := power 8019 13116 13 4 3 (by decide +kernel)
  have h1012 := split_power (n := 8019) (s := 13116) (p := 13) (e := 3) (r := 3) h1010 h1011
  have h1013 := split_power (n := 8019) (s := 13116) (p := 13) (e := 2) (r := 3) h1009 h1012
  have h1014 := split_power (n := 8019) (s := 13116) (p := 13) (e := 1) (r := 3) h1008 h1013
  have h1015 := scan 8019 13116 15 4 (by decide +kernel)
  have h1016 := split_prime (n := 8019) (s := 13116) (p := 13) (r := 3) (by decide) h1015 (fun _ => h1014)
  have h1017 := scan 1146717 2035166 15 3 (by decide +kernel)
  have h1018 := scan 14907321 26602527 15 3 (by decide +kernel)
  have h1019 := power 88209 145369 13 3 3 (by decide +kernel)
  have h1020 := split_power (n := 88209) (s := 145369) (p := 13) (e := 2) (r := 3) h1018 h1019
  have h1021 := split_power (n := 88209) (s := 145369) (p := 13) (e := 1) (r := 3) h1017 h1020
  have h1022 := scan 88209 145369 15 4 (by decide +kernel)
  have h1023 := split_prime (n := 88209) (s := 145369) (p := 13) (r := 3) (by decide) h1022 (fun _ => h1021)
  have h1024 := scan 12613887 22402128 15 3 (by decide +kernel)
  have h1025 := power 970299 1600152 13 2 3 (by decide +kernel)
  have h1026 := split_power (n := 970299) (s := 1600152) (p := 13) (e := 1) (r := 3) h1024 h1025
  have h1027 := scan 970299 1600152 15 4 (by decide +kernel)
  have h1028 := split_prime (n := 970299) (s := 1600152) (p := 13) (r := 3) (by decide) h1027 (fun _ => h1026)
  have h1029 := scan 138752757 246438710 15 3 (by decide +kernel)
  have h1030 := scan 1803785841 3221305995 15 3 (by decide +kernel)
  have h1031 := power 10673289 17602765 13 3 3 (by decide +kernel)
  have h1032 := split_power (n := 10673289) (s := 17602765) (p := 13) (e := 2) (r := 3) h1030 h1031
  have h1033 := split_power (n := 10673289) (s := 17602765) (p := 13) (e := 1) (r := 3) h1029 h1032
  have h1034 := scan 10673289 17602765 15 4 (by decide +kernel)
  have h1035 := split_prime (n := 10673289) (s := 17602765) (p := 13) (r := 3) (by decide) h1034 (fun _ => h1033)
  have h1036 := scan 117406179 193631508 13 4 (by decide +kernel)
  have h1037 := scan 1291467969 2129947681 13 4 (by decide +kernel)
  have h1038 := power 729 1093 11 7 4 (by decide +kernel)
  have h1039 := split_power (n := 729) (s := 1093) (p := 11) (e := 6) (r := 4) h1037 h1038
  have h1040 := split_power (n := 729) (s := 1093) (p := 11) (e := 5) (r := 4) h1036 h1039
  have h1041 := split_power (n := 729) (s := 1093) (p := 11) (e := 4) (r := 4) h1035 h1040
  have h1042 := split_power (n := 729) (s := 1093) (p := 11) (e := 3) (r := 4) h1028 h1041
  have h1043 := split_power (n := 729) (s := 1093) (p := 11) (e := 2) (r := 4) h1023 h1042
  have h1044 := split_power (n := 729) (s := 1093) (p := 11) (e := 1) (r := 4) h1016 h1043
  have h1045 := scan 729 1093 13 5 (by decide +kernel)
  have h1046 := split_prime (n := 729) (s := 1093) (p := 11) (r := 4) (by decide) h1045 (fun _ => h1044)
  have h1047 := advance_search (n := 729) (s := 1093) (p := 9) (r := 4) h1046
  have h1048 := split_prime (n := 729) (s := 1093) (p := 7) (r := 4) (by decide) h1047 (fun _ => h1007)
  exact h1048

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd many count deficiency primeEq positive small noSubset
  apply prefixTinyImpossible (allowed := fun n => n ≤ 7) _ value (by decide) noFive
    base prime coprime largest (by omega) odd many count deficiency primeEq bound positive noSubset small
  intro r lo hi hr
  have range : r = 4 ∨ r = 5 := by omega
  rcases range with rfl | rfl
  · exact length4
  · exact length5
