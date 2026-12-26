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

namespace OddWeirdTinyCase4Coordinates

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


end OddWeirdTinyCase4Coordinates

namespace OddWeirdTinyCase4Coordinates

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

end OddWeirdTinyCase4Coordinates


/-
Tail bounds of the search calculus used by the certificate checker.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

Adapted from the verified Core module of the original search (itself extending H4,
PR #149992). This file uses it for `Search (3^4*7^1) (powerSum 3 4*powerSum 7 1) 9 5`.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdTinyCase4Coordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdTinyCase4Coordinates

namespace OddWeirdTinyCase4Coordinates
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

end OddWeirdTinyCase4Coordinates

namespace OddWeirdTinyCase4Coordinates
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

end OddWeirdTinyCase4Coordinates






namespace OddWeirdTinyCase4Intervals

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


end OddWeirdTinyCase4Intervals

namespace OddWeirdTinyCase4Residues

open OddWeirdTinyCase4Intervals Finset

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

end OddWeirdTinyCase4Residues


namespace OddWeirdTinyCase4Terminal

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

end OddWeirdTinyCase4Terminal

namespace OddWeirdTinyCase4Arithmetic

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

end OddWeirdTinyCase4Arithmetic

namespace OddWeirdTinyCase4Floors

open OddWeirdTinyCase4Coordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdTinyCase4Arithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdTinyCase4Arithmetic.primeTest_true p).mpr prime)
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

end OddWeirdTinyCase4Floors

namespace OddWeirdTinyCase4Floors

open OddWeirdTinyCase4Coordinates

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

end OddWeirdTinyCase4Floors

namespace OddWeirdTinyCase4Floors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdTinyCase4Arithmetic.primeTest p = true := by
  change (if OddWeirdTinyCase4Arithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdTinyCase4Arithmetic.primeTest p = true
  by_cases test : OddWeirdTinyCase4Arithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdTinyCase4Arithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdTinyCase4Arithmetic.primeTest_true]
  · exact OddWeirdTinyCase4Arithmetic.primeTest_true p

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

end OddWeirdTinyCase4Floors

namespace OddWeirdTinyCase4Arithmetic

open OddWeirdTinyCase4Coordinates OddWeirdTinyCase4Floors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdTinyCase4Terminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdTinyCase4Terminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdTinyCase4Terminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdTinyCase4Terminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdTinyCase4Terminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdTinyCase4Residues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdTinyCase4Terminal.powerSum q e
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
  exact candidate.1 (OddWeirdTinyCase4Residues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdTinyCase4Residues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdTinyCase4Residues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdTinyCase4Terminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdTinyCase4Terminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdTinyCase4Terminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdTinyCase4Residues.closed n s || OddWeirdTinyCase4Terminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdTinyCase4Terminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdTinyCase4Terminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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


open OddWeirdTinyCase4Coordinates OddWeirdTinyCase4Floors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdTinyCase4Terminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdTinyCase4Terminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdTinyCase4Terminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdTinyCase4Arithmetic

namespace OddWeirdTinyCase4Arithmetic
open OddWeirdTinyCase4Coordinates
open OddWeirdTinyCase4Floors OddWeirdTinyCase4Residues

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
  OddWeirdTinyCase4Terminal.checkTerminal (10^21) n s p || (fclosed n s || !(primeFast (OddWeirdTinyCase4Terminal.lastPrime n s)))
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
  let total := sigma*OddWeirdTinyCase4Terminal.powerSum q e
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

end OddWeirdTinyCase4Arithmetic

open OddWeirdTinyCase4Arithmetic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem length7 : (State.scan 729 1093 7 7).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := power 56133 104928 17 1 4 (by decide +kernel)
  have h2 := power 1066527 2098560 61 1 3 (by decide +kernel)
  have h3 := power 1066527 2098560 67 1 3 (by decide +kernel)
  have h4 := power 1066527 2098560 71 1 3 (by decide +kernel)
  have h5 := power 1066527 2098560 73 1 3 (by decide +kernel)
  have h6 := power 1066527 2098560 79 1 3 (by decide +kernel)
  have h7 := power 1066527 2098560 83 1 3 (by decide +kernel)
  have h8 := power 1066527 2098560 89 1 3 (by decide +kernel)
  have h9 := power 1066527 2098560 97 1 3 (by decide +kernel)
  have h10 := power 1066527 2098560 101 1 3 (by decide +kernel)
  have h11 := power 1066527 2098560 103 1 3 (by decide +kernel)
  have h12 := power 1066527 2098560 107 1 3 (by decide +kernel)
  have h13 := power 1066527 2098560 109 1 3 (by decide +kernel)
  have h14 := power 1066527 2098560 113 1 3 (by decide +kernel)
  have h15 := power 1066527 2098560 127 1 3 (by decide +kernel)
  have h16 := power 1066527 2098560 131 1 3 (by decide +kernel)
  have h17 := power 1066527 2098560 137 1 3 (by decide +kernel)
  have h18 := power 1066527 2098560 139 1 3 (by decide +kernel)
  have h19 := power 1066527 2098560 149 1 3 (by decide +kernel)
  have h20 := power 1066527 2098560 151 1 3 (by decide +kernel)
  have h21 := power 1066527 2098560 157 1 3 (by decide +kernel)
  have h22 := power 173843901 344163840 167 1 2 (by decide +kernel)
  have h23 := power 173843901 344163840 173 1 2 (by decide +kernel)
  have h24 := power 173843901 344163840 179 1 2 (by decide +kernel)
  have h25 := power 173843901 344163840 181 1 2 (by decide +kernel)
  have h26 := power 173843901 344163840 191 1 2 (by decide +kernel)
  have h27 := power 173843901 344163840 193 1 2 (by decide +kernel)
  have h28 := scan 173843901 344163840 195 3 (by decide +kernel)
  have h29 := split_prime (n := 173843901) (s := 344163840) (p := 193) (r := 2) (by decide) h28 (fun _ => h27)
  have h30 := split_prime (n := 173843901) (s := 344163840) (p := 191) (r := 2) (by decide) h29 (fun _ => h26)
  have h31 := advance_search (n := 173843901) (s := 344163840) (p := 183) (r := 2) h30
  have h32 := split_prime (n := 173843901) (s := 344163840) (p := 181) (r := 2) (by decide) h31 (fun _ => h25)
  have h33 := split_prime (n := 173843901) (s := 344163840) (p := 179) (r := 2) (by decide) h32 (fun _ => h24)
  have h34 := advance_search (n := 173843901) (s := 344163840) (p := 175) (r := 2) h33
  have h35 := split_prime (n := 173843901) (s := 344163840) (p := 173) (r := 2) (by decide) h34 (fun _ => h23)
  have h36 := advance_search (n := 173843901) (s := 344163840) (p := 169) (r := 2) h35
  have h37 := split_prime (n := 173843901) (s := 344163840) (p := 167) (r := 2) (by decide) h36 (fun _ => h22)
  have h38 := advance_search (n := 173843901) (s := 344163840) (p := 165) (r := 2) h37
  have h39 := power 1066527 2098560 163 2 3 (by decide +kernel)
  have h40 := split_power (n := 1066527) (s := 2098560) (p := 163) (e := 1) (r := 3) h38 h39
  have h41 := power 1066527 2098560 167 1 3 (by decide +kernel)
  have h42 := power 1066527 2098560 173 1 3 (by decide +kernel)
  have h43 := power 1066527 2098560 179 1 3 (by decide +kernel)
  have h44 := power 1066527 2098560 181 1 3 (by decide +kernel)
  have h45 := power 1066527 2098560 191 1 3 (by decide +kernel)
  have h46 := power 205839711 407120640 197 1 2 (by decide +kernel)
  have h47 := power 205839711 407120640 199 1 2 (by decide +kernel)
  have h48 := power 205839711 407120640 211 1 2 (by decide +kernel)
  have h49 := scan 205839711 407120640 213 3 (by decide +kernel)
  have h50 := split_prime (n := 205839711) (s := 407120640) (p := 211) (r := 2) (by decide) h49 (fun _ => h48)
  have h51 := advance_search (n := 205839711) (s := 407120640) (p := 201) (r := 2) h50
  have h52 := split_prime (n := 205839711) (s := 407120640) (p := 199) (r := 2) (by decide) h51 (fun _ => h47)
  have h53 := split_prime (n := 205839711) (s := 407120640) (p := 197) (r := 2) (by decide) h52 (fun _ => h46)
  have h54 := advance_search (n := 205839711) (s := 407120640) (p := 195) (r := 2) h53
  have h55 := power 1066527 2098560 193 2 3 (by decide +kernel)
  have h56 := split_power (n := 1066527) (s := 2098560) (p := 193) (e := 1) (r := 3) h54 h55
  have h57 := power 1066527 2098560 197 1 3 (by decide +kernel)
  have h58 := power 212238873 419712000 211 1 2 (by decide +kernel)
  have h59 := scan 212238873 419712000 213 3 (by decide +kernel)
  have h60 := split_prime (n := 212238873) (s := 419712000) (p := 211) (r := 2) (by decide) h59 (fun _ => h58)
  have h61 := advance_search (n := 212238873) (s := 419712000) (p := 201) (r := 2) h60
  have h62 := power 1066527 2098560 199 2 3 (by decide +kernel)
  have h63 := split_power (n := 1066527) (s := 2098560) (p := 199) (e := 1) (r := 3) h61 h62
  have h64 := power 1066527 2098560 211 1 3 (by decide +kernel)
  have h65 := scan 1066527 2098560 213 4 (by decide +kernel)
  have h66 := split_prime (n := 1066527) (s := 2098560) (p := 211) (r := 3) (by decide) h65 (fun _ => h64)
  have h67 := advance_search (n := 1066527) (s := 2098560) (p := 201) (r := 3) h66
  have h68 := split_prime (n := 1066527) (s := 2098560) (p := 199) (r := 3) (by decide) h67 (fun _ => h63)
  have h69 := split_prime (n := 1066527) (s := 2098560) (p := 197) (r := 3) (by decide) h68 (fun _ => h57)
  have h70 := advance_search (n := 1066527) (s := 2098560) (p := 195) (r := 3) h69
  have h71 := split_prime (n := 1066527) (s := 2098560) (p := 193) (r := 3) (by decide) h70 (fun _ => h56)
  have h72 := split_prime (n := 1066527) (s := 2098560) (p := 191) (r := 3) (by decide) h71 (fun _ => h45)
  have h73 := advance_search (n := 1066527) (s := 2098560) (p := 183) (r := 3) h72
  have h74 := split_prime (n := 1066527) (s := 2098560) (p := 181) (r := 3) (by decide) h73 (fun _ => h44)
  have h75 := split_prime (n := 1066527) (s := 2098560) (p := 179) (r := 3) (by decide) h74 (fun _ => h43)
  have h76 := advance_search (n := 1066527) (s := 2098560) (p := 175) (r := 3) h75
  have h77 := split_prime (n := 1066527) (s := 2098560) (p := 173) (r := 3) (by decide) h76 (fun _ => h42)
  have h78 := advance_search (n := 1066527) (s := 2098560) (p := 169) (r := 3) h77
  have h79 := split_prime (n := 1066527) (s := 2098560) (p := 167) (r := 3) (by decide) h78 (fun _ => h41)
  have h80 := advance_search (n := 1066527) (s := 2098560) (p := 165) (r := 3) h79
  have h81 := split_prime (n := 1066527) (s := 2098560) (p := 163) (r := 3) (by decide) h80 (fun _ => h40)
  have h82 := advance_search (n := 1066527) (s := 2098560) (p := 159) (r := 3) h81
  have h83 := split_prime (n := 1066527) (s := 2098560) (p := 157) (r := 3) (by decide) h82 (fun _ => h21)
  have h84 := advance_search (n := 1066527) (s := 2098560) (p := 153) (r := 3) h83
  have h85 := split_prime (n := 1066527) (s := 2098560) (p := 151) (r := 3) (by decide) h84 (fun _ => h20)
  have h86 := split_prime (n := 1066527) (s := 2098560) (p := 149) (r := 3) (by decide) h85 (fun _ => h19)
  have h87 := advance_search (n := 1066527) (s := 2098560) (p := 141) (r := 3) h86
  have h88 := split_prime (n := 1066527) (s := 2098560) (p := 139) (r := 3) (by decide) h87 (fun _ => h18)
  have h89 := split_prime (n := 1066527) (s := 2098560) (p := 137) (r := 3) (by decide) h88 (fun _ => h17)
  have h90 := advance_search (n := 1066527) (s := 2098560) (p := 133) (r := 3) h89
  have h91 := split_prime (n := 1066527) (s := 2098560) (p := 131) (r := 3) (by decide) h90 (fun _ => h16)
  have h92 := advance_search (n := 1066527) (s := 2098560) (p := 129) (r := 3) h91
  have h93 := split_prime (n := 1066527) (s := 2098560) (p := 127) (r := 3) (by decide) h92 (fun _ => h15)
  have h94 := advance_search (n := 1066527) (s := 2098560) (p := 115) (r := 3) h93
  have h95 := split_prime (n := 1066527) (s := 2098560) (p := 113) (r := 3) (by decide) h94 (fun _ => h14)
  have h96 := advance_search (n := 1066527) (s := 2098560) (p := 111) (r := 3) h95
  have h97 := split_prime (n := 1066527) (s := 2098560) (p := 109) (r := 3) (by decide) h96 (fun _ => h13)
  have h98 := split_prime (n := 1066527) (s := 2098560) (p := 107) (r := 3) (by decide) h97 (fun _ => h12)
  have h99 := advance_search (n := 1066527) (s := 2098560) (p := 105) (r := 3) h98
  have h100 := split_prime (n := 1066527) (s := 2098560) (p := 103) (r := 3) (by decide) h99 (fun _ => h11)
  have h101 := split_prime (n := 1066527) (s := 2098560) (p := 101) (r := 3) (by decide) h100 (fun _ => h10)
  have h102 := advance_search (n := 1066527) (s := 2098560) (p := 99) (r := 3) h101
  have h103 := split_prime (n := 1066527) (s := 2098560) (p := 97) (r := 3) (by decide) h102 (fun _ => h9)
  have h104 := advance_search (n := 1066527) (s := 2098560) (p := 91) (r := 3) h103
  have h105 := split_prime (n := 1066527) (s := 2098560) (p := 89) (r := 3) (by decide) h104 (fun _ => h8)
  have h106 := advance_search (n := 1066527) (s := 2098560) (p := 85) (r := 3) h105
  have h107 := split_prime (n := 1066527) (s := 2098560) (p := 83) (r := 3) (by decide) h106 (fun _ => h7)
  have h108 := advance_search (n := 1066527) (s := 2098560) (p := 81) (r := 3) h107
  have h109 := split_prime (n := 1066527) (s := 2098560) (p := 79) (r := 3) (by decide) h108 (fun _ => h6)
  have h110 := advance_search (n := 1066527) (s := 2098560) (p := 75) (r := 3) h109
  have h111 := split_prime (n := 1066527) (s := 2098560) (p := 73) (r := 3) (by decide) h110 (fun _ => h5)
  have h112 := split_prime (n := 1066527) (s := 2098560) (p := 71) (r := 3) (by decide) h111 (fun _ => h4)
  have h113 := advance_search (n := 1066527) (s := 2098560) (p := 69) (r := 3) h112
  have h114 := split_prime (n := 1066527) (s := 2098560) (p := 67) (r := 3) (by decide) h113 (fun _ => h3)
  have h115 := advance_search (n := 1066527) (s := 2098560) (p := 63) (r := 3) h114
  have h116 := split_prime (n := 1066527) (s := 2098560) (p := 61) (r := 3) (by decide) h115 (fun _ => h2)
  have h117 := split_jump (n := 1066527) (s := 2098560) (p := 21) (B := 59) (r := 3) (by decide) (by decide) h116
  have h118 := power 56133 104928 19 2 4 (by decide +kernel)
  have h119 := split_power (n := 56133) (s := 104928) (p := 19) (e := 1) (r := 4) h117 h118
  have h120 := power 56133 104928 23 1 4 (by decide +kernel)
  have h121 := scan 1627857 3147840 31 4 (by decide +kernel)
  have h122 := power 47207853 91392288 31 1 3 (by decide +kernel)
  have h123 := power 47207853 91392288 37 1 3 (by decide +kernel)
  have h124 := power 47207853 91392288 41 1 3 (by decide +kernel)
  have h125 := power 47207853 91392288 43 1 3 (by decide +kernel)
  have h126 := power 47207853 91392288 47 1 3 (by decide +kernel)
  have h127 := power 47207853 91392288 53 1 3 (by decide +kernel)
  have h128 := power 47207853 91392288 59 1 3 (by decide +kernel)
  have h129 := power 47207853 91392288 61 1 3 (by decide +kernel)
  have h130 := scan 47207853 91392288 63 4 (by decide +kernel)
  have h131 := split_prime (n := 47207853) (s := 91392288) (p := 61) (r := 3) (by decide) h130 (fun _ => h129)
  have h132 := split_prime (n := 47207853) (s := 91392288) (p := 59) (r := 3) (by decide) h131 (fun _ => h128)
  have h133 := advance_search (n := 47207853) (s := 91392288) (p := 55) (r := 3) h132
  have h134 := split_prime (n := 47207853) (s := 91392288) (p := 53) (r := 3) (by decide) h133 (fun _ => h127)
  have h135 := advance_search (n := 47207853) (s := 91392288) (p := 49) (r := 3) h134
  have h136 := split_prime (n := 47207853) (s := 91392288) (p := 47) (r := 3) (by decide) h135 (fun _ => h126)
  have h137 := advance_search (n := 47207853) (s := 91392288) (p := 45) (r := 3) h136
  have h138 := split_prime (n := 47207853) (s := 91392288) (p := 43) (r := 3) (by decide) h137 (fun _ => h125)
  have h139 := split_prime (n := 47207853) (s := 91392288) (p := 41) (r := 3) (by decide) h138 (fun _ => h124)
  have h140 := advance_search (n := 47207853) (s := 91392288) (p := 39) (r := 3) h139
  have h141 := split_prime (n := 47207853) (s := 91392288) (p := 37) (r := 3) (by decide) h140 (fun _ => h123)
  have h142 := advance_search (n := 47207853) (s := 91392288) (p := 33) (r := 3) h141
  have h143 := split_prime (n := 47207853) (s := 91392288) (p := 31) (r := 3) (by decide) h142 (fun _ => h122)
  have h144 := power 56133 104928 29 3 4 (by decide +kernel)
  have h145 := split_power (n := 56133) (s := 104928) (p := 29) (e := 2) (r := 4) h143 h144
  have h146 := split_power (n := 56133) (s := 104928) (p := 29) (e := 1) (r := 4) h121 h145
  have h147 := power 64384551 127592448 109 1 2 (by decide +kernel)
  have h148 := power 64384551 127592448 113 1 2 (by decide +kernel)
  have h149 := power 64384551 127592448 127 1 2 (by decide +kernel)
  have h150 := power 64384551 127592448 131 1 2 (by decide +kernel)
  have h151 := power 64384551 127592448 137 1 2 (by decide +kernel)
  have h152 := power 64384551 127592448 139 1 2 (by decide +kernel)
  have h153 := power 64384551 127592448 149 1 2 (by decide +kernel)
  have h154 := power 64384551 127592448 151 1 2 (by decide +kernel)
  have h155 := power 64384551 127592448 157 1 2 (by decide +kernel)
  have h156 := power 64384551 127592448 163 1 2 (by decide +kernel)
  have h157 := power 64384551 127592448 167 1 2 (by decide +kernel)
  have h158 := power 64384551 127592448 173 1 2 (by decide +kernel)
  have h159 := power 64384551 127592448 179 1 2 (by decide +kernel)
  have h160 := power 64384551 127592448 181 1 2 (by decide +kernel)
  have h161 := power 64384551 127592448 191 1 2 (by decide +kernel)
  have h162 := power 64384551 127592448 193 1 2 (by decide +kernel)
  have h163 := power 64384551 127592448 197 1 2 (by decide +kernel)
  have h164 := power 64384551 127592448 199 1 2 (by decide +kernel)
  have h165 := power 64384551 127592448 211 1 2 (by decide +kernel)
  have h166 := power 64384551 127592448 223 1 2 (by decide +kernel)
  have h167 := power 64384551 127592448 227 1 2 (by decide +kernel)
  have h168 := power 64384551 127592448 229 1 2 (by decide +kernel)
  have h169 := power 64384551 127592448 233 1 2 (by decide +kernel)
  have h170 := power 64384551 127592448 239 1 2 (by decide +kernel)
  have h171 := power 64384551 127592448 241 1 2 (by decide +kernel)
  have h172 := power 64384551 127592448 251 1 2 (by decide +kernel)
  have h173 := power 64384551 127592448 257 1 2 (by decide +kernel)
  have h174 := power 64384551 127592448 263 1 2 (by decide +kernel)
  have h175 := power 64384551 127592448 269 1 2 (by decide +kernel)
  have h176 := power 64384551 127592448 271 1 2 (by decide +kernel)
  have h177 := power 64384551 127592448 277 1 2 (by decide +kernel)
  have h178 := power 64384551 127592448 281 1 2 (by decide +kernel)
  have h179 := power 64384551 127592448 283 1 2 (by decide +kernel)
  have h180 := power 64384551 127592448 293 1 2 (by decide +kernel)
  have h181 := power 64384551 127592448 307 1 2 (by decide +kernel)
  have h182 := power 64384551 127592448 311 1 2 (by decide +kernel)
  have h183 := power 64384551 127592448 313 1 2 (by decide +kernel)
  have h184 := scan 64384551 127592448 315 3 (by decide +kernel)
  have h185 := split_prime (n := 64384551) (s := 127592448) (p := 313) (r := 2) (by decide) h184 (fun _ => h183)
  have h186 := split_prime (n := 64384551) (s := 127592448) (p := 311) (r := 2) (by decide) h185 (fun _ => h182)
  have h187 := advance_search (n := 64384551) (s := 127592448) (p := 309) (r := 2) h186
  have h188 := split_prime (n := 64384551) (s := 127592448) (p := 307) (r := 2) (by decide) h187 (fun _ => h181)
  have h189 := advance_search (n := 64384551) (s := 127592448) (p := 295) (r := 2) h188
  have h190 := split_prime (n := 64384551) (s := 127592448) (p := 293) (r := 2) (by decide) h189 (fun _ => h180)
  have h191 := advance_search (n := 64384551) (s := 127592448) (p := 285) (r := 2) h190
  have h192 := split_prime (n := 64384551) (s := 127592448) (p := 283) (r := 2) (by decide) h191 (fun _ => h179)
  have h193 := split_prime (n := 64384551) (s := 127592448) (p := 281) (r := 2) (by decide) h192 (fun _ => h178)
  have h194 := advance_search (n := 64384551) (s := 127592448) (p := 279) (r := 2) h193
  have h195 := split_prime (n := 64384551) (s := 127592448) (p := 277) (r := 2) (by decide) h194 (fun _ => h177)
  have h196 := advance_search (n := 64384551) (s := 127592448) (p := 273) (r := 2) h195
  have h197 := split_prime (n := 64384551) (s := 127592448) (p := 271) (r := 2) (by decide) h196 (fun _ => h176)
  have h198 := split_prime (n := 64384551) (s := 127592448) (p := 269) (r := 2) (by decide) h197 (fun _ => h175)
  have h199 := advance_search (n := 64384551) (s := 127592448) (p := 265) (r := 2) h198
  have h200 := split_prime (n := 64384551) (s := 127592448) (p := 263) (r := 2) (by decide) h199 (fun _ => h174)
  have h201 := advance_search (n := 64384551) (s := 127592448) (p := 259) (r := 2) h200
  have h202 := split_prime (n := 64384551) (s := 127592448) (p := 257) (r := 2) (by decide) h201 (fun _ => h173)
  have h203 := advance_search (n := 64384551) (s := 127592448) (p := 253) (r := 2) h202
  have h204 := split_prime (n := 64384551) (s := 127592448) (p := 251) (r := 2) (by decide) h203 (fun _ => h172)
  have h205 := advance_search (n := 64384551) (s := 127592448) (p := 243) (r := 2) h204
  have h206 := split_prime (n := 64384551) (s := 127592448) (p := 241) (r := 2) (by decide) h205 (fun _ => h171)
  have h207 := split_prime (n := 64384551) (s := 127592448) (p := 239) (r := 2) (by decide) h206 (fun _ => h170)
  have h208 := advance_search (n := 64384551) (s := 127592448) (p := 235) (r := 2) h207
  have h209 := split_prime (n := 64384551) (s := 127592448) (p := 233) (r := 2) (by decide) h208 (fun _ => h169)
  have h210 := advance_search (n := 64384551) (s := 127592448) (p := 231) (r := 2) h209
  have h211 := split_prime (n := 64384551) (s := 127592448) (p := 229) (r := 2) (by decide) h210 (fun _ => h168)
  have h212 := split_prime (n := 64384551) (s := 127592448) (p := 227) (r := 2) (by decide) h211 (fun _ => h167)
  have h213 := advance_search (n := 64384551) (s := 127592448) (p := 225) (r := 2) h212
  have h214 := split_prime (n := 64384551) (s := 127592448) (p := 223) (r := 2) (by decide) h213 (fun _ => h166)
  have h215 := advance_search (n := 64384551) (s := 127592448) (p := 213) (r := 2) h214
  have h216 := split_prime (n := 64384551) (s := 127592448) (p := 211) (r := 2) (by decide) h215 (fun _ => h165)
  have h217 := advance_search (n := 64384551) (s := 127592448) (p := 201) (r := 2) h216
  have h218 := split_prime (n := 64384551) (s := 127592448) (p := 199) (r := 2) (by decide) h217 (fun _ => h164)
  have h219 := split_prime (n := 64384551) (s := 127592448) (p := 197) (r := 2) (by decide) h218 (fun _ => h163)
  have h220 := advance_search (n := 64384551) (s := 127592448) (p := 195) (r := 2) h219
  have h221 := split_prime (n := 64384551) (s := 127592448) (p := 193) (r := 2) (by decide) h220 (fun _ => h162)
  have h222 := split_prime (n := 64384551) (s := 127592448) (p := 191) (r := 2) (by decide) h221 (fun _ => h161)
  have h223 := advance_search (n := 64384551) (s := 127592448) (p := 183) (r := 2) h222
  have h224 := split_prime (n := 64384551) (s := 127592448) (p := 181) (r := 2) (by decide) h223 (fun _ => h160)
  have h225 := split_prime (n := 64384551) (s := 127592448) (p := 179) (r := 2) (by decide) h224 (fun _ => h159)
  have h226 := advance_search (n := 64384551) (s := 127592448) (p := 175) (r := 2) h225
  have h227 := split_prime (n := 64384551) (s := 127592448) (p := 173) (r := 2) (by decide) h226 (fun _ => h158)
  have h228 := advance_search (n := 64384551) (s := 127592448) (p := 169) (r := 2) h227
  have h229 := split_prime (n := 64384551) (s := 127592448) (p := 167) (r := 2) (by decide) h228 (fun _ => h157)
  have h230 := advance_search (n := 64384551) (s := 127592448) (p := 165) (r := 2) h229
  have h231 := split_prime (n := 64384551) (s := 127592448) (p := 163) (r := 2) (by decide) h230 (fun _ => h156)
  have h232 := advance_search (n := 64384551) (s := 127592448) (p := 159) (r := 2) h231
  have h233 := split_prime (n := 64384551) (s := 127592448) (p := 157) (r := 2) (by decide) h232 (fun _ => h155)
  have h234 := advance_search (n := 64384551) (s := 127592448) (p := 153) (r := 2) h233
  have h235 := split_prime (n := 64384551) (s := 127592448) (p := 151) (r := 2) (by decide) h234 (fun _ => h154)
  have h236 := split_prime (n := 64384551) (s := 127592448) (p := 149) (r := 2) (by decide) h235 (fun _ => h153)
  have h237 := advance_search (n := 64384551) (s := 127592448) (p := 141) (r := 2) h236
  have h238 := split_prime (n := 64384551) (s := 127592448) (p := 139) (r := 2) (by decide) h237 (fun _ => h152)
  have h239 := split_prime (n := 64384551) (s := 127592448) (p := 137) (r := 2) (by decide) h238 (fun _ => h151)
  have h240 := advance_search (n := 64384551) (s := 127592448) (p := 133) (r := 2) h239
  have h241 := split_prime (n := 64384551) (s := 127592448) (p := 131) (r := 2) (by decide) h240 (fun _ => h150)
  have h242 := advance_search (n := 64384551) (s := 127592448) (p := 129) (r := 2) h241
  have h243 := split_prime (n := 64384551) (s := 127592448) (p := 127) (r := 2) (by decide) h242 (fun _ => h149)
  have h244 := advance_search (n := 64384551) (s := 127592448) (p := 115) (r := 2) h243
  have h245 := split_prime (n := 64384551) (s := 127592448) (p := 113) (r := 2) (by decide) h244 (fun _ => h148)
  have h246 := advance_search (n := 64384551) (s := 127592448) (p := 111) (r := 2) h245
  have h247 := split_prime (n := 64384551) (s := 127592448) (p := 109) (r := 2) (by decide) h246 (fun _ => h147)
  have h248 := split_jump (n := 64384551) (s := 127592448) (p := 39) (B := 107) (r := 2) (by decide) (by decide) h247
  have h249 := power 1740123 3357696 37 2 3 (by decide +kernel)
  have h250 := split_power (n := 1740123) (s := 3357696) (p := 37) (e := 1) (r := 3) h248 h249
  have h251 := power 1740123 3357696 41 1 3 (by decide +kernel)
  have h252 := power 1740123 3357696 43 1 3 (by decide +kernel)
  have h253 := power 1740123 3357696 47 1 3 (by decide +kernel)
  have h254 := power 1740123 3357696 53 1 3 (by decide +kernel)
  have h255 := power 1740123 3357696 59 1 3 (by decide +kernel)
  have h256 := power 1740123 3357696 61 1 3 (by decide +kernel)
  have h257 := power 116588241 228323328 71 1 2 (by decide +kernel)
  have h258 := power 8510941593 16895926272 137 1 1 (by decide +kernel)
  have h259 := power 8510941593 16895926272 139 1 1 (by decide +kernel)
  have h260 := power 8510941593 16895926272 149 1 1 (by decide +kernel)
  have h261 := power 8510941593 16895926272 151 1 1 (by decide +kernel)
  have h262 := power 8510941593 16895926272 157 1 1 (by decide +kernel)
  have h263 := power 8510941593 16895926272 163 1 1 (by decide +kernel)
  have h264 := power 8510941593 16895926272 167 1 1 (by decide +kernel)
  have h265 := power 8510941593 16895926272 173 1 1 (by decide +kernel)
  have h266 := power 8510941593 16895926272 179 1 1 (by decide +kernel)
  have h267 := power 8510941593 16895926272 181 1 1 (by decide +kernel)
  have h268 := power 8510941593 16895926272 191 1 1 (by decide +kernel)
  have h269 := power 8510941593 16895926272 193 1 1 (by decide +kernel)
  have h270 := power 8510941593 16895926272 197 1 1 (by decide +kernel)
  have h271 := power 8510941593 16895926272 199 1 1 (by decide +kernel)
  have h272 := scan 8510941593 16895926272 201 2 (by decide +kernel)
  have h273 := split_prime (n := 8510941593) (s := 16895926272) (p := 199) (r := 1) (by decide) h272 (fun _ => h271)
  have h274 := split_prime (n := 8510941593) (s := 16895926272) (p := 197) (r := 1) (by decide) h273 (fun _ => h270)
  have h275 := advance_search (n := 8510941593) (s := 16895926272) (p := 195) (r := 1) h274
  have h276 := split_prime (n := 8510941593) (s := 16895926272) (p := 193) (r := 1) (by decide) h275 (fun _ => h269)
  have h277 := split_prime (n := 8510941593) (s := 16895926272) (p := 191) (r := 1) (by decide) h276 (fun _ => h268)
  have h278 := advance_search (n := 8510941593) (s := 16895926272) (p := 183) (r := 1) h277
  have h279 := split_prime (n := 8510941593) (s := 16895926272) (p := 181) (r := 1) (by decide) h278 (fun _ => h267)
  have h280 := split_prime (n := 8510941593) (s := 16895926272) (p := 179) (r := 1) (by decide) h279 (fun _ => h266)
  have h281 := advance_search (n := 8510941593) (s := 16895926272) (p := 175) (r := 1) h280
  have h282 := split_prime (n := 8510941593) (s := 16895926272) (p := 173) (r := 1) (by decide) h281 (fun _ => h265)
  have h283 := advance_search (n := 8510941593) (s := 16895926272) (p := 169) (r := 1) h282
  have h284 := split_prime (n := 8510941593) (s := 16895926272) (p := 167) (r := 1) (by decide) h283 (fun _ => h264)
  have h285 := advance_search (n := 8510941593) (s := 16895926272) (p := 165) (r := 1) h284
  have h286 := split_prime (n := 8510941593) (s := 16895926272) (p := 163) (r := 1) (by decide) h285 (fun _ => h263)
  have h287 := advance_search (n := 8510941593) (s := 16895926272) (p := 159) (r := 1) h286
  have h288 := split_prime (n := 8510941593) (s := 16895926272) (p := 157) (r := 1) (by decide) h287 (fun _ => h262)
  have h289 := advance_search (n := 8510941593) (s := 16895926272) (p := 153) (r := 1) h288
  have h290 := split_prime (n := 8510941593) (s := 16895926272) (p := 151) (r := 1) (by decide) h289 (fun _ => h261)
  have h291 := split_prime (n := 8510941593) (s := 16895926272) (p := 149) (r := 1) (by decide) h290 (fun _ => h260)
  have h292 := advance_search (n := 8510941593) (s := 16895926272) (p := 141) (r := 1) h291
  have h293 := split_prime (n := 8510941593) (s := 16895926272) (p := 139) (r := 1) (by decide) h292 (fun _ => h259)
  have h294 := split_prime (n := 8510941593) (s := 16895926272) (p := 137) (r := 1) (by decide) h293 (fun _ => h258)
  have h295 := advance_search (n := 8510941593) (s := 16895926272) (p := 135) (r := 1) h294
  have h296 := split_jump (n := 8510941593) (s := 16895926272) (p := 75) (B := 133) (r := 1) (by decide) (by decide) h295
  have h297 := power 116588241 228323328 73 2 2 (by decide +kernel)
  have h298 := split_power (n := 116588241) (s := 228323328) (p := 73) (e := 1) (r := 2) h296 h297
  have h299 := power 9210471039 18265866240 127 1 1 (by decide +kernel)
  have h300 := power 9210471039 18265866240 131 1 1 (by decide +kernel)
  have h301 := power 9210471039 18265866240 137 1 1 (by decide +kernel)
  have h302 := power 9210471039 18265866240 139 1 1 (by decide +kernel)
  have h303 := power 9210471039 18265866240 149 1 1 (by decide +kernel)
  have h304 := power 9210471039 18265866240 151 1 1 (by decide +kernel)
  have h305 := scan 9210471039 18265866240 153 2 (by decide +kernel)
  have h306 := split_prime (n := 9210471039) (s := 18265866240) (p := 151) (r := 1) (by decide) h305 (fun _ => h304)
  have h307 := split_prime (n := 9210471039) (s := 18265866240) (p := 149) (r := 1) (by decide) h306 (fun _ => h303)
  have h308 := advance_search (n := 9210471039) (s := 18265866240) (p := 141) (r := 1) h307
  have h309 := split_prime (n := 9210471039) (s := 18265866240) (p := 139) (r := 1) (by decide) h308 (fun _ => h302)
  have h310 := split_prime (n := 9210471039) (s := 18265866240) (p := 137) (r := 1) (by decide) h309 (fun _ => h301)
  have h311 := advance_search (n := 9210471039) (s := 18265866240) (p := 133) (r := 1) h310
  have h312 := split_prime (n := 9210471039) (s := 18265866240) (p := 131) (r := 1) (by decide) h311 (fun _ => h300)
  have h313 := advance_search (n := 9210471039) (s := 18265866240) (p := 129) (r := 1) h312
  have h314 := split_prime (n := 9210471039) (s := 18265866240) (p := 127) (r := 1) (by decide) h313 (fun _ => h299)
  have h315 := advance_search (n := 9210471039) (s := 18265866240) (p := 119) (r := 1) h314
  have h316 := split_jump (n := 9210471039) (s := 18265866240) (p := 81) (B := 117) (r := 1) (by decide) (by decide) h315
  have h317 := power 116588241 228323328 79 2 2 (by decide +kernel)
  have h318 := split_power (n := 116588241) (s := 228323328) (p := 79) (e := 1) (r := 2) h316 h317
  have h319 := power 116588241 228323328 83 1 2 (by decide +kernel)
  have h320 := power 116588241 228323328 89 1 2 (by decide +kernel)
  have h321 := power 116588241 228323328 97 1 2 (by decide +kernel)
  have h322 := power 116588241 228323328 101 1 2 (by decide +kernel)
  have h323 := power 116588241 228323328 103 1 2 (by decide +kernel)
  have h324 := scan 116588241 228323328 105 3 (by decide +kernel)
  have h325 := split_prime (n := 116588241) (s := 228323328) (p := 103) (r := 2) (by decide) h324 (fun _ => h323)
  have h326 := split_prime (n := 116588241) (s := 228323328) (p := 101) (r := 2) (by decide) h325 (fun _ => h322)
  have h327 := advance_search (n := 116588241) (s := 228323328) (p := 99) (r := 2) h326
  have h328 := split_prime (n := 116588241) (s := 228323328) (p := 97) (r := 2) (by decide) h327 (fun _ => h321)
  have h329 := advance_search (n := 116588241) (s := 228323328) (p := 91) (r := 2) h328
  have h330 := split_prime (n := 116588241) (s := 228323328) (p := 89) (r := 2) (by decide) h329 (fun _ => h320)
  have h331 := advance_search (n := 116588241) (s := 228323328) (p := 85) (r := 2) h330
  have h332 := split_prime (n := 116588241) (s := 228323328) (p := 83) (r := 2) (by decide) h331 (fun _ => h319)
  have h333 := advance_search (n := 116588241) (s := 228323328) (p := 81) (r := 2) h332
  have h334 := split_prime (n := 116588241) (s := 228323328) (p := 79) (r := 2) (by decide) h333 (fun _ => h318)
  have h335 := advance_search (n := 116588241) (s := 228323328) (p := 75) (r := 2) h334
  have h336 := split_prime (n := 116588241) (s := 228323328) (p := 73) (r := 2) (by decide) h335 (fun _ => h298)
  have h337 := split_prime (n := 116588241) (s := 228323328) (p := 71) (r := 2) (by decide) h336 (fun _ => h257)
  have h338 := advance_search (n := 116588241) (s := 228323328) (p := 69) (r := 2) h337
  have h339 := power 1740123 3357696 67 2 3 (by decide +kernel)
  have h340 := split_power (n := 1740123) (s := 3357696) (p := 67) (e := 1) (r := 3) h338 h339
  have h341 := power 1740123 3357696 71 1 3 (by decide +kernel)
  have h342 := power 127028979 248469504 79 1 2 (by decide +kernel)
  have h343 := scan 127028979 248469504 81 3 (by decide +kernel)
  have h344 := split_prime (n := 127028979) (s := 248469504) (p := 79) (r := 2) (by decide) h343 (fun _ => h342)
  have h345 := advance_search (n := 127028979) (s := 248469504) (p := 75) (r := 2) h344
  have h346 := power 1740123 3357696 73 2 3 (by decide +kernel)
  have h347 := split_power (n := 1740123) (s := 3357696) (p := 73) (e := 1) (r := 3) h345 h346
  have h348 := scan 1740123 3357696 75 4 (by decide +kernel)
  have h349 := split_prime (n := 1740123) (s := 3357696) (p := 73) (r := 3) (by decide) h348 (fun _ => h347)
  have h350 := split_prime (n := 1740123) (s := 3357696) (p := 71) (r := 3) (by decide) h349 (fun _ => h341)
  have h351 := advance_search (n := 1740123) (s := 3357696) (p := 69) (r := 3) h350
  have h352 := split_prime (n := 1740123) (s := 3357696) (p := 67) (r := 3) (by decide) h351 (fun _ => h340)
  have h353 := advance_search (n := 1740123) (s := 3357696) (p := 63) (r := 3) h352
  have h354 := split_prime (n := 1740123) (s := 3357696) (p := 61) (r := 3) (by decide) h353 (fun _ => h256)
  have h355 := split_prime (n := 1740123) (s := 3357696) (p := 59) (r := 3) (by decide) h354 (fun _ => h255)
  have h356 := advance_search (n := 1740123) (s := 3357696) (p := 55) (r := 3) h355
  have h357 := split_prime (n := 1740123) (s := 3357696) (p := 53) (r := 3) (by decide) h356 (fun _ => h254)
  have h358 := advance_search (n := 1740123) (s := 3357696) (p := 49) (r := 3) h357
  have h359 := split_prime (n := 1740123) (s := 3357696) (p := 47) (r := 3) (by decide) h358 (fun _ => h253)
  have h360 := advance_search (n := 1740123) (s := 3357696) (p := 45) (r := 3) h359
  have h361 := split_prime (n := 1740123) (s := 3357696) (p := 43) (r := 3) (by decide) h360 (fun _ => h252)
  have h362 := split_prime (n := 1740123) (s := 3357696) (p := 41) (r := 3) (by decide) h361 (fun _ => h251)
  have h363 := advance_search (n := 1740123) (s := 3357696) (p := 39) (r := 3) h362
  have h364 := split_prime (n := 1740123) (s := 3357696) (p := 37) (r := 3) (by decide) h363 (fun _ => h250)
  have h365 := advance_search (n := 1740123) (s := 3357696) (p := 33) (r := 3) h364
  have h366 := power 56133 104928 31 2 4 (by decide +kernel)
  have h367 := split_power (n := 56133) (s := 104928) (p := 31) (e := 1) (r := 4) h365 h366
  have h368 := power 2076921 3987264 41 1 3 (by decide +kernel)
  have h369 := power 2076921 3987264 43 1 3 (by decide +kernel)
  have h370 := power 2076921 3987264 47 1 3 (by decide +kernel)
  have h371 := power 2076921 3987264 53 1 3 (by decide +kernel)
  have h372 := power 2076921 3987264 59 1 3 (by decide +kernel)
  have h373 := power 126692181 247210368 67 1 2 (by decide +kernel)
  have h374 := power 126692181 247210368 71 1 2 (by decide +kernel)
  have h375 := power 126692181 247210368 73 1 2 (by decide +kernel)
  have h376 := power 126692181 247210368 79 1 2 (by decide +kernel)
  have h377 := scan 126692181 247210368 81 3 (by decide +kernel)
  have h378 := split_prime (n := 126692181) (s := 247210368) (p := 79) (r := 2) (by decide) h377 (fun _ => h376)
  have h379 := advance_search (n := 126692181) (s := 247210368) (p := 75) (r := 2) h378
  have h380 := split_prime (n := 126692181) (s := 247210368) (p := 73) (r := 2) (by decide) h379 (fun _ => h375)
  have h381 := split_prime (n := 126692181) (s := 247210368) (p := 71) (r := 2) (by decide) h380 (fun _ => h374)
  have h382 := advance_search (n := 126692181) (s := 247210368) (p := 69) (r := 2) h381
  have h383 := split_prime (n := 126692181) (s := 247210368) (p := 67) (r := 2) (by decide) h382 (fun _ => h373)
  have h384 := advance_search (n := 126692181) (s := 247210368) (p := 63) (r := 2) h383
  have h385 := power 2076921 3987264 61 2 3 (by decide +kernel)
  have h386 := split_power (n := 2076921) (s := 3987264) (p := 61) (e := 1) (r := 3) h384 h385
  have h387 := power 2076921 3987264 67 1 3 (by decide +kernel)
  have h388 := scan 2076921 3987264 69 4 (by decide +kernel)
  have h389 := split_prime (n := 2076921) (s := 3987264) (p := 67) (r := 3) (by decide) h388 (fun _ => h387)
  have h390 := advance_search (n := 2076921) (s := 3987264) (p := 63) (r := 3) h389
  have h391 := split_prime (n := 2076921) (s := 3987264) (p := 61) (r := 3) (by decide) h390 (fun _ => h386)
  have h392 := split_prime (n := 2076921) (s := 3987264) (p := 59) (r := 3) (by decide) h391 (fun _ => h372)
  have h393 := advance_search (n := 2076921) (s := 3987264) (p := 55) (r := 3) h392
  have h394 := split_prime (n := 2076921) (s := 3987264) (p := 53) (r := 3) (by decide) h393 (fun _ => h371)
  have h395 := advance_search (n := 2076921) (s := 3987264) (p := 49) (r := 3) h394
  have h396 := split_prime (n := 2076921) (s := 3987264) (p := 47) (r := 3) (by decide) h395 (fun _ => h370)
  have h397 := advance_search (n := 2076921) (s := 3987264) (p := 45) (r := 3) h396
  have h398 := split_prime (n := 2076921) (s := 3987264) (p := 43) (r := 3) (by decide) h397 (fun _ => h369)
  have h399 := split_prime (n := 2076921) (s := 3987264) (p := 41) (r := 3) (by decide) h398 (fun _ => h368)
  have h400 := advance_search (n := 2076921) (s := 3987264) (p := 39) (r := 3) h399
  have h401 := power 56133 104928 37 2 4 (by decide +kernel)
  have h402 := split_power (n := 56133) (s := 104928) (p := 37) (e := 1) (r := 4) h400 h401
  have h403 := scan 2301453 4406976 43 4 (by decide +kernel)
  have h404 := power 94359573 180790944 43 1 3 (by decide +kernel)
  have h405 := power 94359573 180790944 47 1 3 (by decide +kernel)
  have h406 := power 94359573 180790944 53 1 3 (by decide +kernel)
  have h407 := power 94359573 180790944 59 1 3 (by decide +kernel)
  have h408 := power 94359573 180790944 61 1 3 (by decide +kernel)
  have h409 := scan 94359573 180790944 63 4 (by decide +kernel)
  have h410 := split_prime (n := 94359573) (s := 180790944) (p := 61) (r := 3) (by decide) h409 (fun _ => h408)
  have h411 := split_prime (n := 94359573) (s := 180790944) (p := 59) (r := 3) (by decide) h410 (fun _ => h407)
  have h412 := advance_search (n := 94359573) (s := 180790944) (p := 55) (r := 3) h411
  have h413 := split_prime (n := 94359573) (s := 180790944) (p := 53) (r := 3) (by decide) h412 (fun _ => h406)
  have h414 := advance_search (n := 94359573) (s := 180790944) (p := 49) (r := 3) h413
  have h415 := split_prime (n := 94359573) (s := 180790944) (p := 47) (r := 3) (by decide) h414 (fun _ => h405)
  have h416 := advance_search (n := 94359573) (s := 180790944) (p := 45) (r := 3) h415
  have h417 := split_prime (n := 94359573) (s := 180790944) (p := 43) (r := 3) (by decide) h416 (fun _ => h404)
  have h418 := power 56133 104928 41 3 4 (by decide +kernel)
  have h419 := split_power (n := 56133) (s := 104928) (p := 41) (e := 2) (r := 4) h417 h418
  have h420 := split_power (n := 56133) (s := 104928) (p := 41) (e := 1) (r := 4) h403 h419
  have h421 := power 56133 104928 43 1 4 (by decide +kernel)
  have h422 := power 56133 104928 47 1 4 (by decide +kernel)
  have h423 := power 56133 104928 53 1 4 (by decide +kernel)
  have h424 := power 56133 104928 59 1 4 (by decide +kernel)
  have h425 := power 56133 104928 61 1 4 (by decide +kernel)
  have h426 := scan 56133 104928 63 5 (by decide +kernel)
  have h427 := split_prime (n := 56133) (s := 104928) (p := 61) (r := 4) (by decide) h426 (fun _ => h425)
  have h428 := split_prime (n := 56133) (s := 104928) (p := 59) (r := 4) (by decide) h427 (fun _ => h424)
  have h429 := advance_search (n := 56133) (s := 104928) (p := 55) (r := 4) h428
  have h430 := split_prime (n := 56133) (s := 104928) (p := 53) (r := 4) (by decide) h429 (fun _ => h423)
  have h431 := advance_search (n := 56133) (s := 104928) (p := 49) (r := 4) h430
  have h432 := split_prime (n := 56133) (s := 104928) (p := 47) (r := 4) (by decide) h431 (fun _ => h422)
  have h433 := advance_search (n := 56133) (s := 104928) (p := 45) (r := 4) h432
  have h434 := split_prime (n := 56133) (s := 104928) (p := 43) (r := 4) (by decide) h433 (fun _ => h421)
  have h435 := split_prime (n := 56133) (s := 104928) (p := 41) (r := 4) (by decide) h434 (fun _ => h420)
  have h436 := advance_search (n := 56133) (s := 104928) (p := 39) (r := 4) h435
  have h437 := split_prime (n := 56133) (s := 104928) (p := 37) (r := 4) (by decide) h436 (fun _ => h402)
  have h438 := advance_search (n := 56133) (s := 104928) (p := 33) (r := 4) h437
  have h439 := split_prime (n := 56133) (s := 104928) (p := 31) (r := 4) (by decide) h438 (fun _ => h367)
  have h440 := split_prime (n := 56133) (s := 104928) (p := 29) (r := 4) (by decide) h439 (fun _ => h146)
  have h441 := advance_search (n := 56133) (s := 104928) (p := 25) (r := 4) h440
  have h442 := split_prime (n := 56133) (s := 104928) (p := 23) (r := 4) (by decide) h441 (fun _ => h120)
  have h443 := advance_search (n := 56133) (s := 104928) (p := 21) (r := 4) h442
  have h444 := split_prime (n := 56133) (s := 104928) (p := 19) (r := 4) (by decide) h443 (fun _ => h119)
  have h445 := split_prime (n := 56133) (s := 104928) (p := 17) (r := 4) (by decide) h444 (fun _ => h1)
  have h446 := advance_search (n := 56133) (s := 104928) (p := 15) (r := 4) h445
  have h447 := split_jump (n := 56133) (s := 104928) (p := 13) (B := 13) (r := 4) (by decide) (by decide) h446
  have h448 := power 5103 8744 11 2 5 (by decide +kernel)
  have h449 := split_power (n := 5103) (s := 8744) (p := 11) (e := 1) (r := 5) h447 h448
  have h450 := scan 66339 122416 15 5 (by decide +kernel)
  have h451 := power 862407 1600152 17 1 4 (by decide +kernel)
  have h452 := power 16385733 32003040 43 1 3 (by decide +kernel)
  have h453 := power 16385733 32003040 47 1 3 (by decide +kernel)
  have h454 := power 16385733 32003040 53 1 3 (by decide +kernel)
  have h455 := power 16385733 32003040 59 1 3 (by decide +kernel)
  have h456 := power 16385733 32003040 61 1 3 (by decide +kernel)
  have h457 := power 16385733 32003040 67 1 3 (by decide +kernel)
  have h458 := power 16385733 32003040 71 1 3 (by decide +kernel)
  have h459 := power 16385733 32003040 73 1 3 (by decide +kernel)
  have h460 := power 16385733 32003040 79 1 3 (by decide +kernel)
  have h461 := power 16385733 32003040 83 1 3 (by decide +kernel)
  have h462 := power 16385733 32003040 89 1 3 (by decide +kernel)
  have h463 := power 16385733 32003040 97 1 3 (by decide +kernel)
  have h464 := power 16385733 32003040 101 1 3 (by decide +kernel)
  have h465 := power 16385733 32003040 103 1 3 (by decide +kernel)
  have h466 := power 16385733 32003040 107 1 3 (by decide +kernel)
  have h467 := power 16385733 32003040 109 1 3 (by decide +kernel)
  have h468 := power 16385733 32003040 113 1 3 (by decide +kernel)
  have h469 := power 16385733 32003040 127 1 3 (by decide +kernel)
  have h470 := scan 16385733 32003040 129 4 (by decide +kernel)
  have h471 := split_prime (n := 16385733) (s := 32003040) (p := 127) (r := 3) (by decide) h470 (fun _ => h469)
  have h472 := advance_search (n := 16385733) (s := 32003040) (p := 115) (r := 3) h471
  have h473 := split_prime (n := 16385733) (s := 32003040) (p := 113) (r := 3) (by decide) h472 (fun _ => h468)
  have h474 := advance_search (n := 16385733) (s := 32003040) (p := 111) (r := 3) h473
  have h475 := split_prime (n := 16385733) (s := 32003040) (p := 109) (r := 3) (by decide) h474 (fun _ => h467)
  have h476 := split_prime (n := 16385733) (s := 32003040) (p := 107) (r := 3) (by decide) h475 (fun _ => h466)
  have h477 := advance_search (n := 16385733) (s := 32003040) (p := 105) (r := 3) h476
  have h478 := split_prime (n := 16385733) (s := 32003040) (p := 103) (r := 3) (by decide) h477 (fun _ => h465)
  have h479 := split_prime (n := 16385733) (s := 32003040) (p := 101) (r := 3) (by decide) h478 (fun _ => h464)
  have h480 := advance_search (n := 16385733) (s := 32003040) (p := 99) (r := 3) h479
  have h481 := split_prime (n := 16385733) (s := 32003040) (p := 97) (r := 3) (by decide) h480 (fun _ => h463)
  have h482 := advance_search (n := 16385733) (s := 32003040) (p := 91) (r := 3) h481
  have h483 := split_prime (n := 16385733) (s := 32003040) (p := 89) (r := 3) (by decide) h482 (fun _ => h462)
  have h484 := advance_search (n := 16385733) (s := 32003040) (p := 85) (r := 3) h483
  have h485 := split_prime (n := 16385733) (s := 32003040) (p := 83) (r := 3) (by decide) h484 (fun _ => h461)
  have h486 := advance_search (n := 16385733) (s := 32003040) (p := 81) (r := 3) h485
  have h487 := split_prime (n := 16385733) (s := 32003040) (p := 79) (r := 3) (by decide) h486 (fun _ => h460)
  have h488 := advance_search (n := 16385733) (s := 32003040) (p := 75) (r := 3) h487
  have h489 := split_prime (n := 16385733) (s := 32003040) (p := 73) (r := 3) (by decide) h488 (fun _ => h459)
  have h490 := split_prime (n := 16385733) (s := 32003040) (p := 71) (r := 3) (by decide) h489 (fun _ => h458)
  have h491 := advance_search (n := 16385733) (s := 32003040) (p := 69) (r := 3) h490
  have h492 := split_prime (n := 16385733) (s := 32003040) (p := 67) (r := 3) (by decide) h491 (fun _ => h457)
  have h493 := advance_search (n := 16385733) (s := 32003040) (p := 63) (r := 3) h492
  have h494 := split_prime (n := 16385733) (s := 32003040) (p := 61) (r := 3) (by decide) h493 (fun _ => h456)
  have h495 := split_prime (n := 16385733) (s := 32003040) (p := 59) (r := 3) (by decide) h494 (fun _ => h455)
  have h496 := advance_search (n := 16385733) (s := 32003040) (p := 55) (r := 3) h495
  have h497 := split_prime (n := 16385733) (s := 32003040) (p := 53) (r := 3) (by decide) h496 (fun _ => h454)
  have h498 := advance_search (n := 16385733) (s := 32003040) (p := 49) (r := 3) h497
  have h499 := split_prime (n := 16385733) (s := 32003040) (p := 47) (r := 3) (by decide) h498 (fun _ => h453)
  have h500 := advance_search (n := 16385733) (s := 32003040) (p := 45) (r := 3) h499
  have h501 := split_prime (n := 16385733) (s := 32003040) (p := 43) (r := 3) (by decide) h500 (fun _ => h452)
  have h502 := split_jump (n := 16385733) (s := 32003040) (p := 21) (B := 41) (r := 3) (by decide) (by decide) h501
  have h503 := power 862407 1600152 19 2 4 (by decide +kernel)
  have h504 := split_power (n := 862407) (s := 1600152) (p := 19) (e := 1) (r := 4) h502 h503
  have h505 := power 19835361 38403648 31 1 3 (by decide +kernel)
  have h506 := power 19835361 38403648 37 1 3 (by decide +kernel)
  have h507 := power 19835361 38403648 41 1 3 (by decide +kernel)
  have h508 := power 19835361 38403648 43 1 3 (by decide +kernel)
  have h509 := power 19835361 38403648 47 1 3 (by decide +kernel)
  have h510 := power 19835361 38403648 53 1 3 (by decide +kernel)
  have h511 := power 19835361 38403648 59 1 3 (by decide +kernel)
  have h512 := power 19835361 38403648 61 1 3 (by decide +kernel)
  have h513 := power 1328969187 2611448064 71 1 2 (by decide +kernel)
  have h514 := power 1328969187 2611448064 73 1 2 (by decide +kernel)
  have h515 := power 1328969187 2611448064 79 1 2 (by decide +kernel)
  have h516 := power 1328969187 2611448064 83 1 2 (by decide +kernel)
  have h517 := power 1328969187 2611448064 89 1 2 (by decide +kernel)
  have h518 := power 1328969187 2611448064 97 1 2 (by decide +kernel)
  have h519 := power 1328969187 2611448064 101 1 2 (by decide +kernel)
  have h520 := power 1328969187 2611448064 103 1 2 (by decide +kernel)
  have h521 := power 1328969187 2611448064 107 1 2 (by decide +kernel)
  have h522 := power 1328969187 2611448064 109 1 2 (by decide +kernel)
  have h523 := scan 1328969187 2611448064 111 3 (by decide +kernel)
  have h524 := split_prime (n := 1328969187) (s := 2611448064) (p := 109) (r := 2) (by decide) h523 (fun _ => h522)
  have h525 := split_prime (n := 1328969187) (s := 2611448064) (p := 107) (r := 2) (by decide) h524 (fun _ => h521)
  have h526 := advance_search (n := 1328969187) (s := 2611448064) (p := 105) (r := 2) h525
  have h527 := split_prime (n := 1328969187) (s := 2611448064) (p := 103) (r := 2) (by decide) h526 (fun _ => h520)
  have h528 := split_prime (n := 1328969187) (s := 2611448064) (p := 101) (r := 2) (by decide) h527 (fun _ => h519)
  have h529 := advance_search (n := 1328969187) (s := 2611448064) (p := 99) (r := 2) h528
  have h530 := split_prime (n := 1328969187) (s := 2611448064) (p := 97) (r := 2) (by decide) h529 (fun _ => h518)
  have h531 := advance_search (n := 1328969187) (s := 2611448064) (p := 91) (r := 2) h530
  have h532 := split_prime (n := 1328969187) (s := 2611448064) (p := 89) (r := 2) (by decide) h531 (fun _ => h517)
  have h533 := advance_search (n := 1328969187) (s := 2611448064) (p := 85) (r := 2) h532
  have h534 := split_prime (n := 1328969187) (s := 2611448064) (p := 83) (r := 2) (by decide) h533 (fun _ => h516)
  have h535 := advance_search (n := 1328969187) (s := 2611448064) (p := 81) (r := 2) h534
  have h536 := split_prime (n := 1328969187) (s := 2611448064) (p := 79) (r := 2) (by decide) h535 (fun _ => h515)
  have h537 := advance_search (n := 1328969187) (s := 2611448064) (p := 75) (r := 2) h536
  have h538 := split_prime (n := 1328969187) (s := 2611448064) (p := 73) (r := 2) (by decide) h537 (fun _ => h514)
  have h539 := split_prime (n := 1328969187) (s := 2611448064) (p := 71) (r := 2) (by decide) h538 (fun _ => h513)
  have h540 := advance_search (n := 1328969187) (s := 2611448064) (p := 69) (r := 2) h539
  have h541 := power 19835361 38403648 67 2 3 (by decide +kernel)
  have h542 := split_power (n := 19835361) (s := 38403648) (p := 67) (e := 1) (r := 3) h540 h541
  have h543 := power 19835361 38403648 71 1 3 (by decide +kernel)
  have h544 := power 1447981353 2841869952 79 1 2 (by decide +kernel)
  have h545 := power 1447981353 2841869952 83 1 2 (by decide +kernel)
  have h546 := power 1447981353 2841869952 89 1 2 (by decide +kernel)
  have h547 := power 1447981353 2841869952 97 1 2 (by decide +kernel)
  have h548 := power 1447981353 2841869952 101 1 2 (by decide +kernel)
  have h549 := power 1447981353 2841869952 103 1 2 (by decide +kernel)
  have h550 := power 1447981353 2841869952 107 1 2 (by decide +kernel)
  have h551 := power 1447981353 2841869952 109 1 2 (by decide +kernel)
  have h552 := scan 1447981353 2841869952 111 3 (by decide +kernel)
  have h553 := split_prime (n := 1447981353) (s := 2841869952) (p := 109) (r := 2) (by decide) h552 (fun _ => h551)
  have h554 := split_prime (n := 1447981353) (s := 2841869952) (p := 107) (r := 2) (by decide) h553 (fun _ => h550)
  have h555 := advance_search (n := 1447981353) (s := 2841869952) (p := 105) (r := 2) h554
  have h556 := split_prime (n := 1447981353) (s := 2841869952) (p := 103) (r := 2) (by decide) h555 (fun _ => h549)
  have h557 := split_prime (n := 1447981353) (s := 2841869952) (p := 101) (r := 2) (by decide) h556 (fun _ => h548)
  have h558 := advance_search (n := 1447981353) (s := 2841869952) (p := 99) (r := 2) h557
  have h559 := split_prime (n := 1447981353) (s := 2841869952) (p := 97) (r := 2) (by decide) h558 (fun _ => h547)
  have h560 := advance_search (n := 1447981353) (s := 2841869952) (p := 91) (r := 2) h559
  have h561 := split_prime (n := 1447981353) (s := 2841869952) (p := 89) (r := 2) (by decide) h560 (fun _ => h546)
  have h562 := advance_search (n := 1447981353) (s := 2841869952) (p := 85) (r := 2) h561
  have h563 := split_prime (n := 1447981353) (s := 2841869952) (p := 83) (r := 2) (by decide) h562 (fun _ => h545)
  have h564 := advance_search (n := 1447981353) (s := 2841869952) (p := 81) (r := 2) h563
  have h565 := split_prime (n := 1447981353) (s := 2841869952) (p := 79) (r := 2) (by decide) h564 (fun _ => h544)
  have h566 := advance_search (n := 1447981353) (s := 2841869952) (p := 75) (r := 2) h565
  have h567 := power 19835361 38403648 73 2 3 (by decide +kernel)
  have h568 := split_power (n := 19835361) (s := 38403648) (p := 73) (e := 1) (r := 3) h566 h567
  have h569 := scan 19835361 38403648 75 4 (by decide +kernel)
  have h570 := split_prime (n := 19835361) (s := 38403648) (p := 73) (r := 3) (by decide) h569 (fun _ => h568)
  have h571 := split_prime (n := 19835361) (s := 38403648) (p := 71) (r := 3) (by decide) h570 (fun _ => h543)
  have h572 := advance_search (n := 19835361) (s := 38403648) (p := 69) (r := 3) h571
  have h573 := split_prime (n := 19835361) (s := 38403648) (p := 67) (r := 3) (by decide) h572 (fun _ => h542)
  have h574 := advance_search (n := 19835361) (s := 38403648) (p := 63) (r := 3) h573
  have h575 := split_prime (n := 19835361) (s := 38403648) (p := 61) (r := 3) (by decide) h574 (fun _ => h512)
  have h576 := split_prime (n := 19835361) (s := 38403648) (p := 59) (r := 3) (by decide) h575 (fun _ => h511)
  have h577 := advance_search (n := 19835361) (s := 38403648) (p := 55) (r := 3) h576
  have h578 := split_prime (n := 19835361) (s := 38403648) (p := 53) (r := 3) (by decide) h577 (fun _ => h510)
  have h579 := advance_search (n := 19835361) (s := 38403648) (p := 49) (r := 3) h578
  have h580 := split_prime (n := 19835361) (s := 38403648) (p := 47) (r := 3) (by decide) h579 (fun _ => h509)
  have h581 := advance_search (n := 19835361) (s := 38403648) (p := 45) (r := 3) h580
  have h582 := split_prime (n := 19835361) (s := 38403648) (p := 43) (r := 3) (by decide) h581 (fun _ => h508)
  have h583 := split_prime (n := 19835361) (s := 38403648) (p := 41) (r := 3) (by decide) h582 (fun _ => h507)
  have h584 := advance_search (n := 19835361) (s := 38403648) (p := 39) (r := 3) h583
  have h585 := split_prime (n := 19835361) (s := 38403648) (p := 37) (r := 3) (by decide) h584 (fun _ => h506)
  have h586 := advance_search (n := 19835361) (s := 38403648) (p := 33) (r := 3) h585
  have h587 := split_prime (n := 19835361) (s := 38403648) (p := 31) (r := 3) (by decide) h586 (fun _ => h505)
  have h588 := split_jump (n := 19835361) (s := 38403648) (p := 25) (B := 29) (r := 3) (by decide) (by decide) h587
  have h589 := power 862407 1600152 23 2 4 (by decide +kernel)
  have h590 := split_power (n := 862407) (s := 1600152) (p := 23) (e := 1) (r := 4) h588 h589
  have h591 := power 25009803 48004560 31 1 3 (by decide +kernel)
  have h592 := power 25009803 48004560 37 1 3 (by decide +kernel)
  have h593 := power 25009803 48004560 41 1 3 (by decide +kernel)
  have h594 := power 1075421529 2112200640 59 1 2 (by decide +kernel)
  have h595 := power 1075421529 2112200640 61 1 2 (by decide +kernel)
  have h596 := power 1075421529 2112200640 67 1 2 (by decide +kernel)
  have h597 := power 1075421529 2112200640 71 1 2 (by decide +kernel)
  have h598 := power 1075421529 2112200640 73 1 2 (by decide +kernel)
  have h599 := power 1075421529 2112200640 79 1 2 (by decide +kernel)
  have h600 := power 1075421529 2112200640 83 1 2 (by decide +kernel)
  have h601 := power 1075421529 2112200640 89 1 2 (by decide +kernel)
  have h602 := power 1075421529 2112200640 97 1 2 (by decide +kernel)
  have h603 := power 1075421529 2112200640 101 1 2 (by decide +kernel)
  have h604 := power 1075421529 2112200640 103 1 2 (by decide +kernel)
  have h605 := power 1075421529 2112200640 107 1 2 (by decide +kernel)
  have h606 := power 1075421529 2112200640 109 1 2 (by decide +kernel)
  have h607 := power 1075421529 2112200640 113 1 2 (by decide +kernel)
  have h608 := power 1075421529 2112200640 127 1 2 (by decide +kernel)
  have h609 := scan 1075421529 2112200640 129 3 (by decide +kernel)
  have h610 := split_prime (n := 1075421529) (s := 2112200640) (p := 127) (r := 2) (by decide) h609 (fun _ => h608)
  have h611 := advance_search (n := 1075421529) (s := 2112200640) (p := 115) (r := 2) h610
  have h612 := split_prime (n := 1075421529) (s := 2112200640) (p := 113) (r := 2) (by decide) h611 (fun _ => h607)
  have h613 := advance_search (n := 1075421529) (s := 2112200640) (p := 111) (r := 2) h612
  have h614 := split_prime (n := 1075421529) (s := 2112200640) (p := 109) (r := 2) (by decide) h613 (fun _ => h606)
  have h615 := split_prime (n := 1075421529) (s := 2112200640) (p := 107) (r := 2) (by decide) h614 (fun _ => h605)
  have h616 := advance_search (n := 1075421529) (s := 2112200640) (p := 105) (r := 2) h615
  have h617 := split_prime (n := 1075421529) (s := 2112200640) (p := 103) (r := 2) (by decide) h616 (fun _ => h604)
  have h618 := split_prime (n := 1075421529) (s := 2112200640) (p := 101) (r := 2) (by decide) h617 (fun _ => h603)
  have h619 := advance_search (n := 1075421529) (s := 2112200640) (p := 99) (r := 2) h618
  have h620 := split_prime (n := 1075421529) (s := 2112200640) (p := 97) (r := 2) (by decide) h619 (fun _ => h602)
  have h621 := advance_search (n := 1075421529) (s := 2112200640) (p := 91) (r := 2) h620
  have h622 := split_prime (n := 1075421529) (s := 2112200640) (p := 89) (r := 2) (by decide) h621 (fun _ => h601)
  have h623 := advance_search (n := 1075421529) (s := 2112200640) (p := 85) (r := 2) h622
  have h624 := split_prime (n := 1075421529) (s := 2112200640) (p := 83) (r := 2) (by decide) h623 (fun _ => h600)
  have h625 := advance_search (n := 1075421529) (s := 2112200640) (p := 81) (r := 2) h624
  have h626 := split_prime (n := 1075421529) (s := 2112200640) (p := 79) (r := 2) (by decide) h625 (fun _ => h599)
  have h627 := advance_search (n := 1075421529) (s := 2112200640) (p := 75) (r := 2) h626
  have h628 := split_prime (n := 1075421529) (s := 2112200640) (p := 73) (r := 2) (by decide) h627 (fun _ => h598)
  have h629 := split_prime (n := 1075421529) (s := 2112200640) (p := 71) (r := 2) (by decide) h628 (fun _ => h597)
  have h630 := advance_search (n := 1075421529) (s := 2112200640) (p := 69) (r := 2) h629
  have h631 := split_prime (n := 1075421529) (s := 2112200640) (p := 67) (r := 2) (by decide) h630 (fun _ => h596)
  have h632 := advance_search (n := 1075421529) (s := 2112200640) (p := 63) (r := 2) h631
  have h633 := split_prime (n := 1075421529) (s := 2112200640) (p := 61) (r := 2) (by decide) h632 (fun _ => h595)
  have h634 := split_prime (n := 1075421529) (s := 2112200640) (p := 59) (r := 2) (by decide) h633 (fun _ => h594)
  have h635 := advance_search (n := 1075421529) (s := 2112200640) (p := 55) (r := 2) h634
  have h636 := split_jump (n := 1075421529) (s := 2112200640) (p := 45) (B := 53) (r := 2) (by decide) (by decide) h635
  have h637 := power 25009803 48004560 43 2 3 (by decide +kernel)
  have h638 := split_power (n := 25009803) (s := 48004560) (p := 43) (e := 1) (r := 3) h636 h637
  have h639 := power 25009803 48004560 47 1 3 (by decide +kernel)
  have h640 := power 25009803 48004560 53 1 3 (by decide +kernel)
  have h641 := power 25009803 48004560 59 1 3 (by decide +kernel)
  have h642 := power 25009803 48004560 61 1 3 (by decide +kernel)
  have h643 := power 25009803 48004560 67 1 3 (by decide +kernel)
  have h644 := scan 25009803 48004560 69 4 (by decide +kernel)
  have h645 := split_prime (n := 25009803) (s := 48004560) (p := 67) (r := 3) (by decide) h644 (fun _ => h643)
  have h646 := advance_search (n := 25009803) (s := 48004560) (p := 63) (r := 3) h645
  have h647 := split_prime (n := 25009803) (s := 48004560) (p := 61) (r := 3) (by decide) h646 (fun _ => h642)
  have h648 := split_prime (n := 25009803) (s := 48004560) (p := 59) (r := 3) (by decide) h647 (fun _ => h641)
  have h649 := advance_search (n := 25009803) (s := 48004560) (p := 55) (r := 3) h648
  have h650 := split_prime (n := 25009803) (s := 48004560) (p := 53) (r := 3) (by decide) h649 (fun _ => h640)
  have h651 := advance_search (n := 25009803) (s := 48004560) (p := 49) (r := 3) h650
  have h652 := split_prime (n := 25009803) (s := 48004560) (p := 47) (r := 3) (by decide) h651 (fun _ => h639)
  have h653 := advance_search (n := 25009803) (s := 48004560) (p := 45) (r := 3) h652
  have h654 := split_prime (n := 25009803) (s := 48004560) (p := 43) (r := 3) (by decide) h653 (fun _ => h638)
  have h655 := split_prime (n := 25009803) (s := 48004560) (p := 41) (r := 3) (by decide) h654 (fun _ => h593)
  have h656 := advance_search (n := 25009803) (s := 48004560) (p := 39) (r := 3) h655
  have h657 := split_prime (n := 25009803) (s := 48004560) (p := 37) (r := 3) (by decide) h656 (fun _ => h592)
  have h658 := advance_search (n := 25009803) (s := 48004560) (p := 33) (r := 3) h657
  have h659 := split_prime (n := 25009803) (s := 48004560) (p := 31) (r := 3) (by decide) h658 (fun _ => h591)
  have h660 := power 862407 1600152 29 2 4 (by decide +kernel)
  have h661 := split_power (n := 862407) (s := 1600152) (p := 29) (e := 1) (r := 4) h659 h660
  have h662 := power 989180829 1945784832 61 1 2 (by decide +kernel)
  have h663 := power 989180829 1945784832 67 1 2 (by decide +kernel)
  have h664 := power 989180829 1945784832 71 1 2 (by decide +kernel)
  have h665 := power 989180829 1945784832 73 1 2 (by decide +kernel)
  have h666 := power 989180829 1945784832 79 1 2 (by decide +kernel)
  have h667 := power 989180829 1945784832 83 1 2 (by decide +kernel)
  have h668 := power 989180829 1945784832 89 1 2 (by decide +kernel)
  have h669 := power 989180829 1945784832 97 1 2 (by decide +kernel)
  have h670 := power 989180829 1945784832 101 1 2 (by decide +kernel)
  have h671 := power 989180829 1945784832 103 1 2 (by decide +kernel)
  have h672 := power 989180829 1945784832 107 1 2 (by decide +kernel)
  have h673 := power 989180829 1945784832 109 1 2 (by decide +kernel)
  have h674 := power 989180829 1945784832 113 1 2 (by decide +kernel)
  have h675 := power 989180829 1945784832 127 1 2 (by decide +kernel)
  have h676 := power 989180829 1945784832 131 1 2 (by decide +kernel)
  have h677 := power 989180829 1945784832 137 1 2 (by decide +kernel)
  have h678 := power 989180829 1945784832 139 1 2 (by decide +kernel)
  have h679 := power 989180829 1945784832 149 1 2 (by decide +kernel)
  have h680 := power 989180829 1945784832 151 1 2 (by decide +kernel)
  have h681 := power 989180829 1945784832 157 1 2 (by decide +kernel)
  have h682 := power 989180829 1945784832 163 1 2 (by decide +kernel)
  have h683 := scan 989180829 1945784832 165 3 (by decide +kernel)
  have h684 := split_prime (n := 989180829) (s := 1945784832) (p := 163) (r := 2) (by decide) h683 (fun _ => h682)
  have h685 := advance_search (n := 989180829) (s := 1945784832) (p := 159) (r := 2) h684
  have h686 := split_prime (n := 989180829) (s := 1945784832) (p := 157) (r := 2) (by decide) h685 (fun _ => h681)
  have h687 := advance_search (n := 989180829) (s := 1945784832) (p := 153) (r := 2) h686
  have h688 := split_prime (n := 989180829) (s := 1945784832) (p := 151) (r := 2) (by decide) h687 (fun _ => h680)
  have h689 := split_prime (n := 989180829) (s := 1945784832) (p := 149) (r := 2) (by decide) h688 (fun _ => h679)
  have h690 := advance_search (n := 989180829) (s := 1945784832) (p := 141) (r := 2) h689
  have h691 := split_prime (n := 989180829) (s := 1945784832) (p := 139) (r := 2) (by decide) h690 (fun _ => h678)
  have h692 := split_prime (n := 989180829) (s := 1945784832) (p := 137) (r := 2) (by decide) h691 (fun _ => h677)
  have h693 := advance_search (n := 989180829) (s := 1945784832) (p := 133) (r := 2) h692
  have h694 := split_prime (n := 989180829) (s := 1945784832) (p := 131) (r := 2) (by decide) h693 (fun _ => h676)
  have h695 := advance_search (n := 989180829) (s := 1945784832) (p := 129) (r := 2) h694
  have h696 := split_prime (n := 989180829) (s := 1945784832) (p := 127) (r := 2) (by decide) h695 (fun _ => h675)
  have h697 := advance_search (n := 989180829) (s := 1945784832) (p := 115) (r := 2) h696
  have h698 := split_prime (n := 989180829) (s := 1945784832) (p := 113) (r := 2) (by decide) h697 (fun _ => h674)
  have h699 := advance_search (n := 989180829) (s := 1945784832) (p := 111) (r := 2) h698
  have h700 := split_prime (n := 989180829) (s := 1945784832) (p := 109) (r := 2) (by decide) h699 (fun _ => h673)
  have h701 := split_prime (n := 989180829) (s := 1945784832) (p := 107) (r := 2) (by decide) h700 (fun _ => h672)
  have h702 := advance_search (n := 989180829) (s := 1945784832) (p := 105) (r := 2) h701
  have h703 := split_prime (n := 989180829) (s := 1945784832) (p := 103) (r := 2) (by decide) h702 (fun _ => h671)
  have h704 := split_prime (n := 989180829) (s := 1945784832) (p := 101) (r := 2) (by decide) h703 (fun _ => h670)
  have h705 := advance_search (n := 989180829) (s := 1945784832) (p := 99) (r := 2) h704
  have h706 := split_prime (n := 989180829) (s := 1945784832) (p := 97) (r := 2) (by decide) h705 (fun _ => h669)
  have h707 := advance_search (n := 989180829) (s := 1945784832) (p := 91) (r := 2) h706
  have h708 := split_prime (n := 989180829) (s := 1945784832) (p := 89) (r := 2) (by decide) h707 (fun _ => h668)
  have h709 := advance_search (n := 989180829) (s := 1945784832) (p := 85) (r := 2) h708
  have h710 := split_prime (n := 989180829) (s := 1945784832) (p := 83) (r := 2) (by decide) h709 (fun _ => h667)
  have h711 := advance_search (n := 989180829) (s := 1945784832) (p := 81) (r := 2) h710
  have h712 := split_prime (n := 989180829) (s := 1945784832) (p := 79) (r := 2) (by decide) h711 (fun _ => h666)
  have h713 := advance_search (n := 989180829) (s := 1945784832) (p := 75) (r := 2) h712
  have h714 := split_prime (n := 989180829) (s := 1945784832) (p := 73) (r := 2) (by decide) h713 (fun _ => h665)
  have h715 := split_prime (n := 989180829) (s := 1945784832) (p := 71) (r := 2) (by decide) h714 (fun _ => h664)
  have h716 := advance_search (n := 989180829) (s := 1945784832) (p := 69) (r := 2) h715
  have h717 := split_prime (n := 989180829) (s := 1945784832) (p := 67) (r := 2) (by decide) h716 (fun _ => h663)
  have h718 := advance_search (n := 989180829) (s := 1945784832) (p := 63) (r := 2) h717
  have h719 := split_prime (n := 989180829) (s := 1945784832) (p := 61) (r := 2) (by decide) h718 (fun _ => h662)
  have h720 := split_jump (n := 989180829) (s := 1945784832) (p := 39) (B := 59) (r := 2) (by decide) (by decide) h719
  have h721 := power 26734617 51204864 37 2 3 (by decide +kernel)
  have h722 := split_power (n := 26734617) (s := 51204864) (p := 37) (e := 1) (r := 3) h720 h721
  have h723 := power 26734617 51204864 41 1 3 (by decide +kernel)
  have h724 := power 1149588531 2253014016 53 1 2 (by decide +kernel)
  have h725 := power 1149588531 2253014016 59 1 2 (by decide +kernel)
  have h726 := power 1149588531 2253014016 61 1 2 (by decide +kernel)
  have h727 := power 1149588531 2253014016 67 1 2 (by decide +kernel)
  have h728 := power 1149588531 2253014016 71 1 2 (by decide +kernel)
  have h729 := power 1149588531 2253014016 73 1 2 (by decide +kernel)
  have h730 := power 1149588531 2253014016 79 1 2 (by decide +kernel)
  have h731 := power 1149588531 2253014016 83 1 2 (by decide +kernel)
  have h732 := power 1149588531 2253014016 89 1 2 (by decide +kernel)
  have h733 := power 1149588531 2253014016 97 1 2 (by decide +kernel)
  have h734 := power 1149588531 2253014016 101 1 2 (by decide +kernel)
  have h735 := power 1149588531 2253014016 103 1 2 (by decide +kernel)
  have h736 := power 1149588531 2253014016 107 1 2 (by decide +kernel)
  have h737 := power 1149588531 2253014016 109 1 2 (by decide +kernel)
  have h738 := power 1149588531 2253014016 113 1 2 (by decide +kernel)
  have h739 := power 1149588531 2253014016 127 1 2 (by decide +kernel)
  have h740 := power 1149588531 2253014016 131 1 2 (by decide +kernel)
  have h741 := scan 1149588531 2253014016 133 3 (by decide +kernel)
  have h742 := split_prime (n := 1149588531) (s := 2253014016) (p := 131) (r := 2) (by decide) h741 (fun _ => h740)
  have h743 := advance_search (n := 1149588531) (s := 2253014016) (p := 129) (r := 2) h742
  have h744 := split_prime (n := 1149588531) (s := 2253014016) (p := 127) (r := 2) (by decide) h743 (fun _ => h739)
  have h745 := advance_search (n := 1149588531) (s := 2253014016) (p := 115) (r := 2) h744
  have h746 := split_prime (n := 1149588531) (s := 2253014016) (p := 113) (r := 2) (by decide) h745 (fun _ => h738)
  have h747 := advance_search (n := 1149588531) (s := 2253014016) (p := 111) (r := 2) h746
  have h748 := split_prime (n := 1149588531) (s := 2253014016) (p := 109) (r := 2) (by decide) h747 (fun _ => h737)
  have h749 := split_prime (n := 1149588531) (s := 2253014016) (p := 107) (r := 2) (by decide) h748 (fun _ => h736)
  have h750 := advance_search (n := 1149588531) (s := 2253014016) (p := 105) (r := 2) h749
  have h751 := split_prime (n := 1149588531) (s := 2253014016) (p := 103) (r := 2) (by decide) h750 (fun _ => h735)
  have h752 := split_prime (n := 1149588531) (s := 2253014016) (p := 101) (r := 2) (by decide) h751 (fun _ => h734)
  have h753 := advance_search (n := 1149588531) (s := 2253014016) (p := 99) (r := 2) h752
  have h754 := split_prime (n := 1149588531) (s := 2253014016) (p := 97) (r := 2) (by decide) h753 (fun _ => h733)
  have h755 := advance_search (n := 1149588531) (s := 2253014016) (p := 91) (r := 2) h754
  have h756 := split_prime (n := 1149588531) (s := 2253014016) (p := 89) (r := 2) (by decide) h755 (fun _ => h732)
  have h757 := advance_search (n := 1149588531) (s := 2253014016) (p := 85) (r := 2) h756
  have h758 := split_prime (n := 1149588531) (s := 2253014016) (p := 83) (r := 2) (by decide) h757 (fun _ => h731)
  have h759 := advance_search (n := 1149588531) (s := 2253014016) (p := 81) (r := 2) h758
  have h760 := split_prime (n := 1149588531) (s := 2253014016) (p := 79) (r := 2) (by decide) h759 (fun _ => h730)
  have h761 := advance_search (n := 1149588531) (s := 2253014016) (p := 75) (r := 2) h760
  have h762 := split_prime (n := 1149588531) (s := 2253014016) (p := 73) (r := 2) (by decide) h761 (fun _ => h729)
  have h763 := split_prime (n := 1149588531) (s := 2253014016) (p := 71) (r := 2) (by decide) h762 (fun _ => h728)
  have h764 := advance_search (n := 1149588531) (s := 2253014016) (p := 69) (r := 2) h763
  have h765 := split_prime (n := 1149588531) (s := 2253014016) (p := 67) (r := 2) (by decide) h764 (fun _ => h727)
  have h766 := advance_search (n := 1149588531) (s := 2253014016) (p := 63) (r := 2) h765
  have h767 := split_prime (n := 1149588531) (s := 2253014016) (p := 61) (r := 2) (by decide) h766 (fun _ => h726)
  have h768 := split_prime (n := 1149588531) (s := 2253014016) (p := 59) (r := 2) (by decide) h767 (fun _ => h725)
  have h769 := advance_search (n := 1149588531) (s := 2253014016) (p := 55) (r := 2) h768
  have h770 := split_prime (n := 1149588531) (s := 2253014016) (p := 53) (r := 2) (by decide) h769 (fun _ => h724)
  have h771 := advance_search (n := 1149588531) (s := 2253014016) (p := 49) (r := 2) h770
  have h772 := split_jump (n := 1149588531) (s := 2253014016) (p := 45) (B := 47) (r := 2) (by decide) (by decide) h771
  have h773 := power 26734617 51204864 43 2 3 (by decide +kernel)
  have h774 := split_power (n := 26734617) (s := 51204864) (p := 43) (e := 1) (r := 3) h772 h773
  have h775 := power 1256526999 2457833472 53 1 2 (by decide +kernel)
  have h776 := power 1256526999 2457833472 59 1 2 (by decide +kernel)
  have h777 := power 1256526999 2457833472 61 1 2 (by decide +kernel)
  have h778 := power 1256526999 2457833472 67 1 2 (by decide +kernel)
  have h779 := power 1256526999 2457833472 71 1 2 (by decide +kernel)
  have h780 := power 1256526999 2457833472 73 1 2 (by decide +kernel)
  have h781 := power 1256526999 2457833472 79 1 2 (by decide +kernel)
  have h782 := scan 1256526999 2457833472 81 3 (by decide +kernel)
  have h783 := split_prime (n := 1256526999) (s := 2457833472) (p := 79) (r := 2) (by decide) h782 (fun _ => h781)
  have h784 := advance_search (n := 1256526999) (s := 2457833472) (p := 75) (r := 2) h783
  have h785 := split_prime (n := 1256526999) (s := 2457833472) (p := 73) (r := 2) (by decide) h784 (fun _ => h780)
  have h786 := split_prime (n := 1256526999) (s := 2457833472) (p := 71) (r := 2) (by decide) h785 (fun _ => h779)
  have h787 := advance_search (n := 1256526999) (s := 2457833472) (p := 69) (r := 2) h786
  have h788 := split_prime (n := 1256526999) (s := 2457833472) (p := 67) (r := 2) (by decide) h787 (fun _ => h778)
  have h789 := advance_search (n := 1256526999) (s := 2457833472) (p := 63) (r := 2) h788
  have h790 := split_prime (n := 1256526999) (s := 2457833472) (p := 61) (r := 2) (by decide) h789 (fun _ => h777)
  have h791 := split_prime (n := 1256526999) (s := 2457833472) (p := 59) (r := 2) (by decide) h790 (fun _ => h776)
  have h792 := advance_search (n := 1256526999) (s := 2457833472) (p := 55) (r := 2) h791
  have h793 := split_prime (n := 1256526999) (s := 2457833472) (p := 53) (r := 2) (by decide) h792 (fun _ => h775)
  have h794 := advance_search (n := 1256526999) (s := 2457833472) (p := 49) (r := 2) h793
  have h795 := power 26734617 51204864 47 2 3 (by decide +kernel)
  have h796 := split_power (n := 26734617) (s := 51204864) (p := 47) (e := 1) (r := 3) h794 h795
  have h797 := power 26734617 51204864 53 1 3 (by decide +kernel)
  have h798 := power 1577342403 3072291840 61 1 2 (by decide +kernel)
  have h799 := power 1577342403 3072291840 67 1 2 (by decide +kernel)
  have h800 := scan 1577342403 3072291840 69 3 (by decide +kernel)
  have h801 := split_prime (n := 1577342403) (s := 3072291840) (p := 67) (r := 2) (by decide) h800 (fun _ => h799)
  have h802 := advance_search (n := 1577342403) (s := 3072291840) (p := 63) (r := 2) h801
  have h803 := split_prime (n := 1577342403) (s := 3072291840) (p := 61) (r := 2) (by decide) h802 (fun _ => h798)
  have h804 := power 26734617 51204864 59 2 3 (by decide +kernel)
  have h805 := split_power (n := 26734617) (s := 51204864) (p := 59) (e := 1) (r := 3) h803 h804
  have h806 := power 26734617 51204864 61 1 3 (by decide +kernel)
  have h807 := power 1791219339 3481930752 71 1 2 (by decide +kernel)
  have h808 := power 1791219339 3481930752 73 1 2 (by decide +kernel)
  have h809 := scan 1791219339 3481930752 75 3 (by decide +kernel)
  have h810 := split_prime (n := 1791219339) (s := 3481930752) (p := 73) (r := 2) (by decide) h809 (fun _ => h808)
  have h811 := split_prime (n := 1791219339) (s := 3481930752) (p := 71) (r := 2) (by decide) h810 (fun _ => h807)
  have h812 := advance_search (n := 1791219339) (s := 3481930752) (p := 69) (r := 2) h811
  have h813 := power 26734617 51204864 67 2 3 (by decide +kernel)
  have h814 := split_power (n := 26734617) (s := 51204864) (p := 67) (e := 1) (r := 3) h812 h813
  have h815 := scan 26734617 51204864 69 4 (by decide +kernel)
  have h816 := split_prime (n := 26734617) (s := 51204864) (p := 67) (r := 3) (by decide) h815 (fun _ => h814)
  have h817 := advance_search (n := 26734617) (s := 51204864) (p := 63) (r := 3) h816
  have h818 := split_prime (n := 26734617) (s := 51204864) (p := 61) (r := 3) (by decide) h817 (fun _ => h806)
  have h819 := split_prime (n := 26734617) (s := 51204864) (p := 59) (r := 3) (by decide) h818 (fun _ => h805)
  have h820 := advance_search (n := 26734617) (s := 51204864) (p := 55) (r := 3) h819
  have h821 := split_prime (n := 26734617) (s := 51204864) (p := 53) (r := 3) (by decide) h820 (fun _ => h797)
  have h822 := advance_search (n := 26734617) (s := 51204864) (p := 49) (r := 3) h821
  have h823 := split_prime (n := 26734617) (s := 51204864) (p := 47) (r := 3) (by decide) h822 (fun _ => h796)
  have h824 := advance_search (n := 26734617) (s := 51204864) (p := 45) (r := 3) h823
  have h825 := split_prime (n := 26734617) (s := 51204864) (p := 43) (r := 3) (by decide) h824 (fun _ => h774)
  have h826 := split_prime (n := 26734617) (s := 51204864) (p := 41) (r := 3) (by decide) h825 (fun _ => h723)
  have h827 := advance_search (n := 26734617) (s := 51204864) (p := 39) (r := 3) h826
  have h828 := split_prime (n := 26734617) (s := 51204864) (p := 37) (r := 3) (by decide) h827 (fun _ => h722)
  have h829 := advance_search (n := 26734617) (s := 51204864) (p := 33) (r := 3) h828
  have h830 := power 862407 1600152 31 2 4 (by decide +kernel)
  have h831 := split_power (n := 862407) (s := 1600152) (p := 31) (e := 1) (r := 4) h829 h830
  have h832 := power 31909059 60805776 41 1 3 (by decide +kernel)
  have h833 := power 1372089537 2675454144 47 1 2 (by decide +kernel)
  have h834 := power 1372089537 2675454144 53 1 2 (by decide +kernel)
  have h835 := power 1372089537 2675454144 59 1 2 (by decide +kernel)
  have h836 := power 1372089537 2675454144 61 1 2 (by decide +kernel)
  have h837 := power 1372089537 2675454144 67 1 2 (by decide +kernel)
  have h838 := power 1372089537 2675454144 71 1 2 (by decide +kernel)
  have h839 := power 1372089537 2675454144 73 1 2 (by decide +kernel)
  have h840 := power 1372089537 2675454144 79 1 2 (by decide +kernel)
  have h841 := scan 1372089537 2675454144 81 3 (by decide +kernel)
  have h842 := split_prime (n := 1372089537) (s := 2675454144) (p := 79) (r := 2) (by decide) h841 (fun _ => h840)
  have h843 := advance_search (n := 1372089537) (s := 2675454144) (p := 75) (r := 2) h842
  have h844 := split_prime (n := 1372089537) (s := 2675454144) (p := 73) (r := 2) (by decide) h843 (fun _ => h839)
  have h845 := split_prime (n := 1372089537) (s := 2675454144) (p := 71) (r := 2) (by decide) h844 (fun _ => h838)
  have h846 := advance_search (n := 1372089537) (s := 2675454144) (p := 69) (r := 2) h845
  have h847 := split_prime (n := 1372089537) (s := 2675454144) (p := 67) (r := 2) (by decide) h846 (fun _ => h837)
  have h848 := advance_search (n := 1372089537) (s := 2675454144) (p := 63) (r := 2) h847
  have h849 := split_prime (n := 1372089537) (s := 2675454144) (p := 61) (r := 2) (by decide) h848 (fun _ => h836)
  have h850 := split_prime (n := 1372089537) (s := 2675454144) (p := 59) (r := 2) (by decide) h849 (fun _ => h835)
  have h851 := advance_search (n := 1372089537) (s := 2675454144) (p := 55) (r := 2) h850
  have h852 := split_prime (n := 1372089537) (s := 2675454144) (p := 53) (r := 2) (by decide) h851 (fun _ => h834)
  have h853 := advance_search (n := 1372089537) (s := 2675454144) (p := 49) (r := 2) h852
  have h854 := split_prime (n := 1372089537) (s := 2675454144) (p := 47) (r := 2) (by decide) h853 (fun _ => h833)
  have h855 := advance_search (n := 1372089537) (s := 2675454144) (p := 45) (r := 2) h854
  have h856 := power 31909059 60805776 43 2 3 (by decide +kernel)
  have h857 := split_power (n := 31909059) (s := 60805776) (p := 43) (e := 1) (r := 3) h855 h856
  have h858 := power 31909059 60805776 47 1 3 (by decide +kernel)
  have h859 := scan 31909059 60805776 49 4 (by decide +kernel)
  have h860 := split_prime (n := 31909059) (s := 60805776) (p := 47) (r := 3) (by decide) h859 (fun _ => h858)
  have h861 := advance_search (n := 31909059) (s := 60805776) (p := 45) (r := 3) h860
  have h862 := split_prime (n := 31909059) (s := 60805776) (p := 43) (r := 3) (by decide) h861 (fun _ => h857)
  have h863 := split_prime (n := 31909059) (s := 60805776) (p := 41) (r := 3) (by decide) h862 (fun _ => h832)
  have h864 := advance_search (n := 31909059) (s := 60805776) (p := 39) (r := 3) h863
  have h865 := power 862407 1600152 37 2 4 (by decide +kernel)
  have h866 := split_power (n := 862407) (s := 1600152) (p := 37) (e := 1) (r := 4) h864 h865
  have h867 := power 862407 1600152 41 1 4 (by decide +kernel)
  have h868 := power 37083501 70406688 47 1 3 (by decide +kernel)
  have h869 := scan 37083501 70406688 49 4 (by decide +kernel)
  have h870 := split_prime (n := 37083501) (s := 70406688) (p := 47) (r := 3) (by decide) h869 (fun _ => h868)
  have h871 := advance_search (n := 37083501) (s := 70406688) (p := 45) (r := 3) h870
  have h872 := power 862407 1600152 43 2 4 (by decide +kernel)
  have h873 := split_power (n := 862407) (s := 1600152) (p := 43) (e := 1) (r := 4) h871 h872
  have h874 := scan 862407 1600152 45 5 (by decide +kernel)
  have h875 := split_prime (n := 862407) (s := 1600152) (p := 43) (r := 4) (by decide) h874 (fun _ => h873)
  have h876 := split_prime (n := 862407) (s := 1600152) (p := 41) (r := 4) (by decide) h875 (fun _ => h867)
  have h877 := advance_search (n := 862407) (s := 1600152) (p := 39) (r := 4) h876
  have h878 := split_prime (n := 862407) (s := 1600152) (p := 37) (r := 4) (by decide) h877 (fun _ => h866)
  have h879 := advance_search (n := 862407) (s := 1600152) (p := 33) (r := 4) h878
  have h880 := split_prime (n := 862407) (s := 1600152) (p := 31) (r := 4) (by decide) h879 (fun _ => h831)
  have h881 := split_prime (n := 862407) (s := 1600152) (p := 29) (r := 4) (by decide) h880 (fun _ => h661)
  have h882 := advance_search (n := 862407) (s := 1600152) (p := 25) (r := 4) h881
  have h883 := split_prime (n := 862407) (s := 1600152) (p := 23) (r := 4) (by decide) h882 (fun _ => h590)
  have h884 := advance_search (n := 862407) (s := 1600152) (p := 21) (r := 4) h883
  have h885 := split_prime (n := 862407) (s := 1600152) (p := 19) (r := 4) (by decide) h884 (fun _ => h504)
  have h886 := split_prime (n := 862407) (s := 1600152) (p := 17) (r := 4) (by decide) h885 (fun _ => h451)
  have h887 := advance_search (n := 862407) (s := 1600152) (p := 15) (r := 4) h886
  have h888 := power 5103 8744 13 3 5 (by decide +kernel)
  have h889 := split_power (n := 5103) (s := 8744) (p := 13) (e := 2) (r := 5) h887 h888
  have h890 := split_power (n := 5103) (s := 8744) (p := 13) (e := 1) (r := 5) h450 h889
  have h891 := scan 86751 157392 19 5 (by decide +kernel)
  have h892 := power 28020573 53688160 23 1 3 (by decide +kernel)
  have h893 := power 28020573 53688160 29 1 3 (by decide +kernel)
  have h894 := power 28020573 53688160 31 1 3 (by decide +kernel)
  have h895 := power 28020573 53688160 37 1 3 (by decide +kernel)
  have h896 := power 28020573 53688160 41 1 3 (by decide +kernel)
  have h897 := power 1204884639 2362279040 53 1 2 (by decide +kernel)
  have h898 := power 1204884639 2362279040 59 1 2 (by decide +kernel)
  have h899 := power 1204884639 2362279040 61 1 2 (by decide +kernel)
  have h900 := power 1204884639 2362279040 67 1 2 (by decide +kernel)
  have h901 := power 1204884639 2362279040 71 1 2 (by decide +kernel)
  have h902 := power 1204884639 2362279040 73 1 2 (by decide +kernel)
  have h903 := power 1204884639 2362279040 79 1 2 (by decide +kernel)
  have h904 := power 1204884639 2362279040 83 1 2 (by decide +kernel)
  have h905 := power 1204884639 2362279040 89 1 2 (by decide +kernel)
  have h906 := power 1204884639 2362279040 97 1 2 (by decide +kernel)
  have h907 := power 1204884639 2362279040 101 1 2 (by decide +kernel)
  have h908 := power 1204884639 2362279040 103 1 2 (by decide +kernel)
  have h909 := power 1204884639 2362279040 107 1 2 (by decide +kernel)
  have h910 := power 1204884639 2362279040 109 1 2 (by decide +kernel)
  have h911 := power 1204884639 2362279040 113 1 2 (by decide +kernel)
  have h912 := power 1204884639 2362279040 127 1 2 (by decide +kernel)
  have h913 := power 1204884639 2362279040 131 1 2 (by decide +kernel)
  have h914 := power 1204884639 2362279040 137 1 2 (by decide +kernel)
  have h915 := scan 1204884639 2362279040 139 3 (by decide +kernel)
  have h916 := split_prime (n := 1204884639) (s := 2362279040) (p := 137) (r := 2) (by decide) h915 (fun _ => h914)
  have h917 := advance_search (n := 1204884639) (s := 2362279040) (p := 133) (r := 2) h916
  have h918 := split_prime (n := 1204884639) (s := 2362279040) (p := 131) (r := 2) (by decide) h917 (fun _ => h913)
  have h919 := advance_search (n := 1204884639) (s := 2362279040) (p := 129) (r := 2) h918
  have h920 := split_prime (n := 1204884639) (s := 2362279040) (p := 127) (r := 2) (by decide) h919 (fun _ => h912)
  have h921 := advance_search (n := 1204884639) (s := 2362279040) (p := 115) (r := 2) h920
  have h922 := split_prime (n := 1204884639) (s := 2362279040) (p := 113) (r := 2) (by decide) h921 (fun _ => h911)
  have h923 := advance_search (n := 1204884639) (s := 2362279040) (p := 111) (r := 2) h922
  have h924 := split_prime (n := 1204884639) (s := 2362279040) (p := 109) (r := 2) (by decide) h923 (fun _ => h910)
  have h925 := split_prime (n := 1204884639) (s := 2362279040) (p := 107) (r := 2) (by decide) h924 (fun _ => h909)
  have h926 := advance_search (n := 1204884639) (s := 2362279040) (p := 105) (r := 2) h925
  have h927 := split_prime (n := 1204884639) (s := 2362279040) (p := 103) (r := 2) (by decide) h926 (fun _ => h908)
  have h928 := split_prime (n := 1204884639) (s := 2362279040) (p := 101) (r := 2) (by decide) h927 (fun _ => h907)
  have h929 := advance_search (n := 1204884639) (s := 2362279040) (p := 99) (r := 2) h928
  have h930 := split_prime (n := 1204884639) (s := 2362279040) (p := 97) (r := 2) (by decide) h929 (fun _ => h906)
  have h931 := advance_search (n := 1204884639) (s := 2362279040) (p := 91) (r := 2) h930
  have h932 := split_prime (n := 1204884639) (s := 2362279040) (p := 89) (r := 2) (by decide) h931 (fun _ => h905)
  have h933 := advance_search (n := 1204884639) (s := 2362279040) (p := 85) (r := 2) h932
  have h934 := split_prime (n := 1204884639) (s := 2362279040) (p := 83) (r := 2) (by decide) h933 (fun _ => h904)
  have h935 := advance_search (n := 1204884639) (s := 2362279040) (p := 81) (r := 2) h934
  have h936 := split_prime (n := 1204884639) (s := 2362279040) (p := 79) (r := 2) (by decide) h935 (fun _ => h903)
  have h937 := advance_search (n := 1204884639) (s := 2362279040) (p := 75) (r := 2) h936
  have h938 := split_prime (n := 1204884639) (s := 2362279040) (p := 73) (r := 2) (by decide) h937 (fun _ => h902)
  have h939 := split_prime (n := 1204884639) (s := 2362279040) (p := 71) (r := 2) (by decide) h938 (fun _ => h901)
  have h940 := advance_search (n := 1204884639) (s := 2362279040) (p := 69) (r := 2) h939
  have h941 := split_prime (n := 1204884639) (s := 2362279040) (p := 67) (r := 2) (by decide) h940 (fun _ => h900)
  have h942 := advance_search (n := 1204884639) (s := 2362279040) (p := 63) (r := 2) h941
  have h943 := split_prime (n := 1204884639) (s := 2362279040) (p := 61) (r := 2) (by decide) h942 (fun _ => h899)
  have h944 := split_prime (n := 1204884639) (s := 2362279040) (p := 59) (r := 2) (by decide) h943 (fun _ => h898)
  have h945 := advance_search (n := 1204884639) (s := 2362279040) (p := 55) (r := 2) h944
  have h946 := split_prime (n := 1204884639) (s := 2362279040) (p := 53) (r := 2) (by decide) h945 (fun _ => h897)
  have h947 := advance_search (n := 1204884639) (s := 2362279040) (p := 51) (r := 2) h946
  have h948 := split_jump (n := 1204884639) (s := 2362279040) (p := 45) (B := 49) (r := 2) (by decide) (by decide) h947
  have h949 := power 28020573 53688160 43 2 3 (by decide +kernel)
  have h950 := split_power (n := 28020573) (s := 53688160) (p := 43) (e := 1) (r := 3) h948 h949
  have h951 := power 1316966931 2577031680 53 1 2 (by decide +kernel)
  have h952 := power 1316966931 2577031680 59 1 2 (by decide +kernel)
  have h953 := power 1316966931 2577031680 61 1 2 (by decide +kernel)
  have h954 := power 1316966931 2577031680 67 1 2 (by decide +kernel)
  have h955 := power 1316966931 2577031680 71 1 2 (by decide +kernel)
  have h956 := power 1316966931 2577031680 73 1 2 (by decide +kernel)
  have h957 := power 1316966931 2577031680 79 1 2 (by decide +kernel)
  have h958 := scan 1316966931 2577031680 81 3 (by decide +kernel)
  have h959 := split_prime (n := 1316966931) (s := 2577031680) (p := 79) (r := 2) (by decide) h958 (fun _ => h957)
  have h960 := advance_search (n := 1316966931) (s := 2577031680) (p := 75) (r := 2) h959
  have h961 := split_prime (n := 1316966931) (s := 2577031680) (p := 73) (r := 2) (by decide) h960 (fun _ => h956)
  have h962 := split_prime (n := 1316966931) (s := 2577031680) (p := 71) (r := 2) (by decide) h961 (fun _ => h955)
  have h963 := advance_search (n := 1316966931) (s := 2577031680) (p := 69) (r := 2) h962
  have h964 := split_prime (n := 1316966931) (s := 2577031680) (p := 67) (r := 2) (by decide) h963 (fun _ => h954)
  have h965 := advance_search (n := 1316966931) (s := 2577031680) (p := 63) (r := 2) h964
  have h966 := split_prime (n := 1316966931) (s := 2577031680) (p := 61) (r := 2) (by decide) h965 (fun _ => h953)
  have h967 := split_prime (n := 1316966931) (s := 2577031680) (p := 59) (r := 2) (by decide) h966 (fun _ => h952)
  have h968 := advance_search (n := 1316966931) (s := 2577031680) (p := 55) (r := 2) h967
  have h969 := split_prime (n := 1316966931) (s := 2577031680) (p := 53) (r := 2) (by decide) h968 (fun _ => h951)
  have h970 := advance_search (n := 1316966931) (s := 2577031680) (p := 49) (r := 2) h969
  have h971 := power 28020573 53688160 47 2 3 (by decide +kernel)
  have h972 := split_power (n := 28020573) (s := 53688160) (p := 47) (e := 1) (r := 3) h970 h971
  have h973 := power 28020573 53688160 53 1 3 (by decide +kernel)
  have h974 := power 1653213807 3221289600 61 1 2 (by decide +kernel)
  have h975 := power 1653213807 3221289600 67 1 2 (by decide +kernel)
  have h976 := power 1653213807 3221289600 71 1 2 (by decide +kernel)
  have h977 := power 1653213807 3221289600 73 1 2 (by decide +kernel)
  have h978 := scan 1653213807 3221289600 75 3 (by decide +kernel)
  have h979 := split_prime (n := 1653213807) (s := 3221289600) (p := 73) (r := 2) (by decide) h978 (fun _ => h977)
  have h980 := split_prime (n := 1653213807) (s := 3221289600) (p := 71) (r := 2) (by decide) h979 (fun _ => h976)
  have h981 := advance_search (n := 1653213807) (s := 3221289600) (p := 69) (r := 2) h980
  have h982 := split_prime (n := 1653213807) (s := 3221289600) (p := 67) (r := 2) (by decide) h981 (fun _ => h975)
  have h983 := advance_search (n := 1653213807) (s := 3221289600) (p := 63) (r := 2) h982
  have h984 := split_prime (n := 1653213807) (s := 3221289600) (p := 61) (r := 2) (by decide) h983 (fun _ => h974)
  have h985 := power 28020573 53688160 59 2 3 (by decide +kernel)
  have h986 := split_power (n := 28020573) (s := 53688160) (p := 59) (e := 1) (r := 3) h984 h985
  have h987 := power 1709254953 3328665920 67 1 2 (by decide +kernel)
  have h988 := power 1709254953 3328665920 71 1 2 (by decide +kernel)
  have h989 := power 1709254953 3328665920 73 1 2 (by decide +kernel)
  have h990 := power 1709254953 3328665920 79 1 2 (by decide +kernel)
  have h991 := scan 1709254953 3328665920 81 3 (by decide +kernel)
  have h992 := split_prime (n := 1709254953) (s := 3328665920) (p := 79) (r := 2) (by decide) h991 (fun _ => h990)
  have h993 := advance_search (n := 1709254953) (s := 3328665920) (p := 75) (r := 2) h992
  have h994 := split_prime (n := 1709254953) (s := 3328665920) (p := 73) (r := 2) (by decide) h993 (fun _ => h989)
  have h995 := split_prime (n := 1709254953) (s := 3328665920) (p := 71) (r := 2) (by decide) h994 (fun _ => h988)
  have h996 := advance_search (n := 1709254953) (s := 3328665920) (p := 69) (r := 2) h995
  have h997 := split_prime (n := 1709254953) (s := 3328665920) (p := 67) (r := 2) (by decide) h996 (fun _ => h987)
  have h998 := advance_search (n := 1709254953) (s := 3328665920) (p := 63) (r := 2) h997
  have h999 := power 28020573 53688160 61 2 3 (by decide +kernel)
  have h1000 := split_power (n := 28020573) (s := 53688160) (p := 61) (e := 1) (r := 3) h998 h999
  have h1001 := scan 28020573 53688160 63 4 (by decide +kernel)
  have h1002 := split_prime (n := 28020573) (s := 53688160) (p := 61) (r := 3) (by decide) h1001 (fun _ => h1000)
  have h1003 := split_prime (n := 28020573) (s := 53688160) (p := 59) (r := 3) (by decide) h1002 (fun _ => h986)
  have h1004 := advance_search (n := 28020573) (s := 53688160) (p := 55) (r := 3) h1003
  have h1005 := split_prime (n := 28020573) (s := 53688160) (p := 53) (r := 3) (by decide) h1004 (fun _ => h973)
  have h1006 := advance_search (n := 28020573) (s := 53688160) (p := 49) (r := 3) h1005
  have h1007 := split_prime (n := 28020573) (s := 53688160) (p := 47) (r := 3) (by decide) h1006 (fun _ => h972)
  have h1008 := advance_search (n := 28020573) (s := 53688160) (p := 45) (r := 3) h1007
  have h1009 := split_prime (n := 28020573) (s := 53688160) (p := 43) (r := 3) (by decide) h1008 (fun _ => h950)
  have h1010 := split_prime (n := 28020573) (s := 53688160) (p := 41) (r := 3) (by decide) h1009 (fun _ => h896)
  have h1011 := advance_search (n := 28020573) (s := 53688160) (p := 39) (r := 3) h1010
  have h1012 := split_prime (n := 28020573) (s := 53688160) (p := 37) (r := 3) (by decide) h1011 (fun _ => h895)
  have h1013 := advance_search (n := 28020573) (s := 53688160) (p := 33) (r := 3) h1012
  have h1014 := split_prime (n := 28020573) (s := 53688160) (p := 31) (r := 3) (by decide) h1013 (fun _ => h894)
  have h1015 := split_prime (n := 28020573) (s := 53688160) (p := 29) (r := 3) (by decide) h1014 (fun _ => h893)
  have h1016 := advance_search (n := 28020573) (s := 53688160) (p := 25) (r := 3) h1015
  have h1017 := split_prime (n := 28020573) (s := 53688160) (p := 23) (r := 3) (by decide) h1016 (fun _ => h892)
  have h1018 := split_jump (n := 28020573) (s := 53688160) (p := 21) (B := 21) (r := 3) (by decide) (by decide) h1017
  have h1019 := power 1474767 2684408 19 2 4 (by decide +kernel)
  have h1020 := split_power (n := 1474767) (s := 2684408) (p := 19) (e := 1) (r := 4) h1018 h1019
  have h1021 := power 33919641 64425792 29 1 3 (by decide +kernel)
  have h1022 := power 1051508871 2061625344 53 1 2 (by decide +kernel)
  have h1023 := power 1051508871 2061625344 59 1 2 (by decide +kernel)
  have h1024 := power 1051508871 2061625344 61 1 2 (by decide +kernel)
  have h1025 := power 1051508871 2061625344 67 1 2 (by decide +kernel)
  have h1026 := power 1051508871 2061625344 71 1 2 (by decide +kernel)
  have h1027 := power 1051508871 2061625344 73 1 2 (by decide +kernel)
  have h1028 := power 1051508871 2061625344 79 1 2 (by decide +kernel)
  have h1029 := power 1051508871 2061625344 83 1 2 (by decide +kernel)
  have h1030 := power 1051508871 2061625344 89 1 2 (by decide +kernel)
  have h1031 := power 1051508871 2061625344 97 1 2 (by decide +kernel)
  have h1032 := power 1051508871 2061625344 101 1 2 (by decide +kernel)
  have h1033 := power 1051508871 2061625344 103 1 2 (by decide +kernel)
  have h1034 := power 1051508871 2061625344 107 1 2 (by decide +kernel)
  have h1035 := power 1051508871 2061625344 109 1 2 (by decide +kernel)
  have h1036 := scan 1051508871 2061625344 111 3 (by decide +kernel)
  have h1037 := split_prime (n := 1051508871) (s := 2061625344) (p := 109) (r := 2) (by decide) h1036 (fun _ => h1035)
  have h1038 := split_prime (n := 1051508871) (s := 2061625344) (p := 107) (r := 2) (by decide) h1037 (fun _ => h1034)
  have h1039 := advance_search (n := 1051508871) (s := 2061625344) (p := 105) (r := 2) h1038
  have h1040 := split_prime (n := 1051508871) (s := 2061625344) (p := 103) (r := 2) (by decide) h1039 (fun _ => h1033)
  have h1041 := split_prime (n := 1051508871) (s := 2061625344) (p := 101) (r := 2) (by decide) h1040 (fun _ => h1032)
  have h1042 := advance_search (n := 1051508871) (s := 2061625344) (p := 99) (r := 2) h1041
  have h1043 := split_prime (n := 1051508871) (s := 2061625344) (p := 97) (r := 2) (by decide) h1042 (fun _ => h1031)
  have h1044 := advance_search (n := 1051508871) (s := 2061625344) (p := 91) (r := 2) h1043
  have h1045 := split_prime (n := 1051508871) (s := 2061625344) (p := 89) (r := 2) (by decide) h1044 (fun _ => h1030)
  have h1046 := advance_search (n := 1051508871) (s := 2061625344) (p := 85) (r := 2) h1045
  have h1047 := split_prime (n := 1051508871) (s := 2061625344) (p := 83) (r := 2) (by decide) h1046 (fun _ => h1029)
  have h1048 := advance_search (n := 1051508871) (s := 2061625344) (p := 81) (r := 2) h1047
  have h1049 := split_prime (n := 1051508871) (s := 2061625344) (p := 79) (r := 2) (by decide) h1048 (fun _ => h1028)
  have h1050 := advance_search (n := 1051508871) (s := 2061625344) (p := 75) (r := 2) h1049
  have h1051 := split_prime (n := 1051508871) (s := 2061625344) (p := 73) (r := 2) (by decide) h1050 (fun _ => h1027)
  have h1052 := split_prime (n := 1051508871) (s := 2061625344) (p := 71) (r := 2) (by decide) h1051 (fun _ => h1026)
  have h1053 := advance_search (n := 1051508871) (s := 2061625344) (p := 69) (r := 2) h1052
  have h1054 := split_prime (n := 1051508871) (s := 2061625344) (p := 67) (r := 2) (by decide) h1053 (fun _ => h1025)
  have h1055 := advance_search (n := 1051508871) (s := 2061625344) (p := 63) (r := 2) h1054
  have h1056 := split_prime (n := 1051508871) (s := 2061625344) (p := 61) (r := 2) (by decide) h1055 (fun _ => h1024)
  have h1057 := split_prime (n := 1051508871) (s := 2061625344) (p := 59) (r := 2) (by decide) h1056 (fun _ => h1023)
  have h1058 := advance_search (n := 1051508871) (s := 2061625344) (p := 55) (r := 2) h1057
  have h1059 := split_prime (n := 1051508871) (s := 2061625344) (p := 53) (r := 2) (by decide) h1058 (fun _ => h1022)
  have h1060 := advance_search (n := 1051508871) (s := 2061625344) (p := 51) (r := 2) h1059
  have h1061 := split_jump (n := 1051508871) (s := 2061625344) (p := 33) (B := 49) (r := 2) (by decide) (by decide) h1060
  have h1062 := power 33919641 64425792 31 2 3 (by decide +kernel)
  have h1063 := split_power (n := 33919641) (s := 64425792) (p := 31) (e := 1) (r := 3) h1061 h1062
  have h1064 := power 1255026717 2448180096 41 1 2 (by decide +kernel)
  have h1065 := power 1255026717 2448180096 43 1 2 (by decide +kernel)
  have h1066 := power 1255026717 2448180096 47 1 2 (by decide +kernel)
  have h1067 := power 1255026717 2448180096 53 1 2 (by decide +kernel)
  have h1068 := power 1255026717 2448180096 59 1 2 (by decide +kernel)
  have h1069 := power 1255026717 2448180096 61 1 2 (by decide +kernel)
  have h1070 := scan 1255026717 2448180096 63 3 (by decide +kernel)
  have h1071 := split_prime (n := 1255026717) (s := 2448180096) (p := 61) (r := 2) (by decide) h1070 (fun _ => h1069)
  have h1072 := split_prime (n := 1255026717) (s := 2448180096) (p := 59) (r := 2) (by decide) h1071 (fun _ => h1068)
  have h1073 := advance_search (n := 1255026717) (s := 2448180096) (p := 55) (r := 2) h1072
  have h1074 := split_prime (n := 1255026717) (s := 2448180096) (p := 53) (r := 2) (by decide) h1073 (fun _ => h1067)
  have h1075 := advance_search (n := 1255026717) (s := 2448180096) (p := 49) (r := 2) h1074
  have h1076 := split_prime (n := 1255026717) (s := 2448180096) (p := 47) (r := 2) (by decide) h1075 (fun _ => h1066)
  have h1077 := advance_search (n := 1255026717) (s := 2448180096) (p := 45) (r := 2) h1076
  have h1078 := split_prime (n := 1255026717) (s := 2448180096) (p := 43) (r := 2) (by decide) h1077 (fun _ => h1065)
  have h1079 := split_prime (n := 1255026717) (s := 2448180096) (p := 41) (r := 2) (by decide) h1078 (fun _ => h1064)
  have h1080 := split_jump (n := 1255026717) (s := 2448180096) (p := 39) (B := 39) (r := 2) (by decide) (by decide) h1079
  have h1081 := power 33919641 64425792 37 2 3 (by decide +kernel)
  have h1082 := split_power (n := 33919641) (s := 64425792) (p := 37) (e := 1) (r := 3) h1080 h1081
  have h1083 := power 33919641 64425792 41 1 3 (by decide +kernel)
  have h1084 := power 1458544563 2834734848 47 1 2 (by decide +kernel)
  have h1085 := power 1458544563 2834734848 53 1 2 (by decide +kernel)
  have h1086 := power 1458544563 2834734848 59 1 2 (by decide +kernel)
  have h1087 := power 1458544563 2834734848 61 1 2 (by decide +kernel)
  have h1088 := scan 1458544563 2834734848 63 3 (by decide +kernel)
  have h1089 := split_prime (n := 1458544563) (s := 2834734848) (p := 61) (r := 2) (by decide) h1088 (fun _ => h1087)
  have h1090 := split_prime (n := 1458544563) (s := 2834734848) (p := 59) (r := 2) (by decide) h1089 (fun _ => h1086)
  have h1091 := advance_search (n := 1458544563) (s := 2834734848) (p := 55) (r := 2) h1090
  have h1092 := split_prime (n := 1458544563) (s := 2834734848) (p := 53) (r := 2) (by decide) h1091 (fun _ => h1085)
  have h1093 := advance_search (n := 1458544563) (s := 2834734848) (p := 49) (r := 2) h1092
  have h1094 := split_prime (n := 1458544563) (s := 2834734848) (p := 47) (r := 2) (by decide) h1093 (fun _ => h1084)
  have h1095 := advance_search (n := 1458544563) (s := 2834734848) (p := 45) (r := 2) h1094
  have h1096 := power 33919641 64425792 43 2 3 (by decide +kernel)
  have h1097 := split_power (n := 33919641) (s := 64425792) (p := 43) (e := 1) (r := 3) h1095 h1096
  have h1098 := scan 33919641 64425792 45 4 (by decide +kernel)
  have h1099 := split_prime (n := 33919641) (s := 64425792) (p := 43) (r := 3) (by decide) h1098 (fun _ => h1097)
  have h1100 := split_prime (n := 33919641) (s := 64425792) (p := 41) (r := 3) (by decide) h1099 (fun _ => h1083)
  have h1101 := advance_search (n := 33919641) (s := 64425792) (p := 39) (r := 3) h1100
  have h1102 := split_prime (n := 33919641) (s := 64425792) (p := 37) (r := 3) (by decide) h1101 (fun _ => h1082)
  have h1103 := advance_search (n := 33919641) (s := 64425792) (p := 33) (r := 3) h1102
  have h1104 := split_prime (n := 33919641) (s := 64425792) (p := 31) (r := 3) (by decide) h1103 (fun _ => h1063)
  have h1105 := split_prime (n := 33919641) (s := 64425792) (p := 29) (r := 3) (by decide) h1104 (fun _ => h1021)
  have h1106 := advance_search (n := 33919641) (s := 64425792) (p := 25) (r := 3) h1105
  have h1107 := power 1474767 2684408 23 2 4 (by decide +kernel)
  have h1108 := split_power (n := 1474767) (s := 2684408) (p := 23) (e := 1) (r := 4) h1106 h1107
  have h1109 := power 42768243 80532240 31 1 3 (by decide +kernel)
  have h1110 := power 1582424991 3060225120 41 1 2 (by decide +kernel)
  have h1111 := power 1582424991 3060225120 43 1 2 (by decide +kernel)
  have h1112 := scan 1582424991 3060225120 45 3 (by decide +kernel)
  have h1113 := split_prime (n := 1582424991) (s := 3060225120) (p := 43) (r := 2) (by decide) h1112 (fun _ => h1111)
  have h1114 := split_prime (n := 1582424991) (s := 3060225120) (p := 41) (r := 2) (by decide) h1113 (fun _ => h1110)
  have h1115 := advance_search (n := 1582424991) (s := 3060225120) (p := 39) (r := 2) h1114
  have h1116 := power 42768243 80532240 37 2 3 (by decide +kernel)
  have h1117 := split_power (n := 42768243) (s := 80532240) (p := 37) (e := 1) (r := 3) h1115 h1116
  have h1118 := scan 42768243 80532240 39 4 (by decide +kernel)
  have h1119 := split_prime (n := 42768243) (s := 80532240) (p := 37) (r := 3) (by decide) h1118 (fun _ => h1117)
  have h1120 := advance_search (n := 42768243) (s := 80532240) (p := 33) (r := 3) h1119
  have h1121 := split_prime (n := 42768243) (s := 80532240) (p := 31) (r := 3) (by decide) h1120 (fun _ => h1109)
  have h1122 := scan 1240279047 2338119368 31 4 (by decide +kernel)
  have h1123 := power 1474767 2684408 29 3 4 (by decide +kernel)
  have h1124 := split_power (n := 1474767) (s := 2684408) (p := 29) (e := 2) (r := 4) h1122 h1123
  have h1125 := split_power (n := 1474767) (s := 2684408) (p := 29) (e := 1) (r := 4) h1121 h1124
  have h1126 := power 1691557749 3264240128 41 1 2 (by decide +kernel)
  have h1127 := power 72736983207 143626565632 79 1 1 (by decide +kernel)
  have h1128 := power 72736983207 143626565632 83 1 1 (by decide +kernel)
  have h1129 := power 72736983207 143626565632 89 1 1 (by decide +kernel)
  have h1130 := power 72736983207 143626565632 97 1 1 (by decide +kernel)
  have h1131 := power 72736983207 143626565632 101 1 1 (by decide +kernel)
  have h1132 := power 72736983207 143626565632 103 1 1 (by decide +kernel)
  have h1133 := scan 72736983207 143626565632 105 2 (by decide +kernel)
  have h1134 := split_prime (n := 72736983207) (s := 143626565632) (p := 103) (r := 1) (by decide) h1133 (fun _ => h1132)
  have h1135 := split_prime (n := 72736983207) (s := 143626565632) (p := 101) (r := 1) (by decide) h1134 (fun _ => h1131)
  have h1136 := advance_search (n := 72736983207) (s := 143626565632) (p := 99) (r := 1) h1135
  have h1137 := split_prime (n := 72736983207) (s := 143626565632) (p := 97) (r := 1) (by decide) h1136 (fun _ => h1130)
  have h1138 := advance_search (n := 72736983207) (s := 143626565632) (p := 91) (r := 1) h1137
  have h1139 := split_prime (n := 72736983207) (s := 143626565632) (p := 89) (r := 1) (by decide) h1138 (fun _ => h1129)
  have h1140 := advance_search (n := 72736983207) (s := 143626565632) (p := 85) (r := 1) h1139
  have h1141 := split_prime (n := 72736983207) (s := 143626565632) (p := 83) (r := 1) (by decide) h1140 (fun _ => h1128)
  have h1142 := advance_search (n := 72736983207) (s := 143626565632) (p := 81) (r := 1) h1141
  have h1143 := split_prime (n := 72736983207) (s := 143626565632) (p := 79) (r := 1) (by decide) h1142 (fun _ => h1127)
  have h1144 := split_jump (n := 72736983207) (s := 143626565632) (p := 45) (B := 77) (r := 1) (by decide) (by decide) h1143
  have h1145 := power 1691557749 3264240128 43 2 2 (by decide +kernel)
  have h1146 := split_power (n := 1691557749) (s := 3264240128) (p := 43) (e := 1) (r := 2) h1144 h1145
  have h1147 := scan 1691557749 3264240128 45 3 (by decide +kernel)
  have h1148 := split_prime (n := 1691557749) (s := 3264240128) (p := 43) (r := 2) (by decide) h1147 (fun _ => h1146)
  have h1149 := split_prime (n := 1691557749) (s := 3264240128) (p := 41) (r := 2) (by decide) h1148 (fun _ => h1126)
  have h1150 := advance_search (n := 1691557749) (s := 3264240128) (p := 39) (r := 2) h1149
  have h1151 := power 45717777 85901056 37 2 3 (by decide +kernel)
  have h1152 := split_power (n := 45717777) (s := 85901056) (p := 37) (e := 1) (r := 3) h1150 h1151
  have h1153 := power 45717777 85901056 41 1 3 (by decide +kernel)
  have h1154 := power 45717777 85901056 43 1 3 (by decide +kernel)
  have h1155 := scan 45717777 85901056 45 4 (by decide +kernel)
  have h1156 := split_prime (n := 45717777) (s := 85901056) (p := 43) (r := 3) (by decide) h1155 (fun _ => h1154)
  have h1157 := split_prime (n := 45717777) (s := 85901056) (p := 41) (r := 3) (by decide) h1156 (fun _ => h1153)
  have h1158 := advance_search (n := 45717777) (s := 85901056) (p := 39) (r := 3) h1157
  have h1159 := split_prime (n := 45717777) (s := 85901056) (p := 37) (r := 3) (by decide) h1158 (fun _ => h1152)
  have h1160 := advance_search (n := 45717777) (s := 85901056) (p := 33) (r := 3) h1159
  have h1161 := power 1474767 2684408 31 2 4 (by decide +kernel)
  have h1162 := split_power (n := 1474767) (s := 2684408) (p := 31) (e := 1) (r := 4) h1160 h1161
  have h1163 := power 1474767 2684408 37 1 4 (by decide +kernel)
  have h1164 := scan 1474767 2684408 39 5 (by decide +kernel)
  have h1165 := split_prime (n := 1474767) (s := 2684408) (p := 37) (r := 4) (by decide) h1164 (fun _ => h1163)
  have h1166 := advance_search (n := 1474767) (s := 2684408) (p := 33) (r := 4) h1165
  have h1167 := split_prime (n := 1474767) (s := 2684408) (p := 31) (r := 4) (by decide) h1166 (fun _ => h1162)
  have h1168 := split_prime (n := 1474767) (s := 2684408) (p := 29) (r := 4) (by decide) h1167 (fun _ => h1125)
  have h1169 := advance_search (n := 1474767) (s := 2684408) (p := 25) (r := 4) h1168
  have h1170 := split_prime (n := 1474767) (s := 2684408) (p := 23) (r := 4) (by decide) h1169 (fun _ => h1108)
  have h1171 := advance_search (n := 1474767) (s := 2684408) (p := 21) (r := 4) h1170
  have h1172 := split_prime (n := 1474767) (s := 2684408) (p := 19) (r := 4) (by decide) h1171 (fun _ => h1020)
  have h1173 := power 5103 8744 17 3 5 (by decide +kernel)
  have h1174 := split_power (n := 5103) (s := 8744) (p := 17) (e := 2) (r := 5) h1172 h1173
  have h1175 := split_power (n := 5103) (s := 8744) (p := 17) (e := 1) (r := 5) h891 h1174
  have h1176 := power 64670319 125913600 37 1 2 (by decide +kernel)
  have h1177 := power 64670319 125913600 41 1 2 (by decide +kernel)
  have h1178 := power 2780823717 5540198400 263 1 1 (by decide +kernel)
  have h1179 := power 2780823717 5540198400 269 1 1 (by decide +kernel)
  have h1180 := power 2780823717 5540198400 271 1 1 (by decide +kernel)
  have h1181 := power 2780823717 5540198400 277 1 1 (by decide +kernel)
  have h1182 := power 2780823717 5540198400 281 1 1 (by decide +kernel)
  have h1183 := power 2780823717 5540198400 283 1 1 (by decide +kernel)
  have h1184 := power 2780823717 5540198400 293 1 1 (by decide +kernel)
  have h1185 := power 2780823717 5540198400 307 1 1 (by decide +kernel)
  have h1186 := power 2780823717 5540198400 311 1 1 (by decide +kernel)
  have h1187 := power 2780823717 5540198400 313 1 1 (by decide +kernel)
  have h1188 := power 2780823717 5540198400 317 1 1 (by decide +kernel)
  have h1189 := power 2780823717 5540198400 331 1 1 (by decide +kernel)
  have h1190 := power 2780823717 5540198400 337 1 1 (by decide +kernel)
  have h1191 := power 2780823717 5540198400 347 1 1 (by decide +kernel)
  have h1192 := power 2780823717 5540198400 349 1 1 (by decide +kernel)
  have h1193 := power 2780823717 5540198400 353 1 1 (by decide +kernel)
  have h1194 := power 2780823717 5540198400 359 1 1 (by decide +kernel)
  have h1195 := power 2780823717 5540198400 367 1 1 (by decide +kernel)
  have h1196 := power 2780823717 5540198400 373 1 1 (by decide +kernel)
  have h1197 := power 2780823717 5540198400 379 1 1 (by decide +kernel)
  have h1198 := power 2780823717 5540198400 383 1 1 (by decide +kernel)
  have h1199 := power 2780823717 5540198400 389 1 1 (by decide +kernel)
  have h1200 := power 2780823717 5540198400 397 1 1 (by decide +kernel)
  have h1201 := power 2780823717 5540198400 401 1 1 (by decide +kernel)
  have h1202 := power 2780823717 5540198400 409 1 1 (by decide +kernel)
  have h1203 := power 2780823717 5540198400 419 1 1 (by decide +kernel)
  have h1204 := power 2780823717 5540198400 421 1 1 (by decide +kernel)
  have h1205 := power 2780823717 5540198400 431 1 1 (by decide +kernel)
  have h1206 := power 2780823717 5540198400 433 1 1 (by decide +kernel)
  have h1207 := power 2780823717 5540198400 439 1 1 (by decide +kernel)
  have h1208 := power 2780823717 5540198400 443 1 1 (by decide +kernel)
  have h1209 := power 2780823717 5540198400 449 1 1 (by decide +kernel)
  have h1210 := power 2780823717 5540198400 457 1 1 (by decide +kernel)
  have h1211 := power 2780823717 5540198400 461 1 1 (by decide +kernel)
  have h1212 := power 2780823717 5540198400 463 1 1 (by decide +kernel)
  have h1213 := power 2780823717 5540198400 467 1 1 (by decide +kernel)
  have h1214 := power 2780823717 5540198400 479 1 1 (by decide +kernel)
  have h1215 := power 2780823717 5540198400 487 1 1 (by decide +kernel)
  have h1216 := power 2780823717 5540198400 491 1 1 (by decide +kernel)
  have h1217 := power 2780823717 5540198400 499 1 1 (by decide +kernel)
  have h1218 := power 2780823717 5540198400 503 1 1 (by decide +kernel)
  have h1219 := power 2780823717 5540198400 509 1 1 (by decide +kernel)
  have h1220 := power 2780823717 5540198400 521 1 1 (by decide +kernel)
  have h1221 := power 2780823717 5540198400 523 1 1 (by decide +kernel)
  have h1222 := power 2780823717 5540198400 541 1 1 (by decide +kernel)
  have h1223 := scan 2780823717 5540198400 543 2 (by decide +kernel)
  have h1224 := split_prime (n := 2780823717) (s := 5540198400) (p := 541) (r := 1) (by decide) h1223 (fun _ => h1222)
  have h1225 := advance_search (n := 2780823717) (s := 5540198400) (p := 525) (r := 1) h1224
  have h1226 := split_prime (n := 2780823717) (s := 5540198400) (p := 523) (r := 1) (by decide) h1225 (fun _ => h1221)
  have h1227 := split_prime (n := 2780823717) (s := 5540198400) (p := 521) (r := 1) (by decide) h1226 (fun _ => h1220)
  have h1228 := advance_search (n := 2780823717) (s := 5540198400) (p := 511) (r := 1) h1227
  have h1229 := split_prime (n := 2780823717) (s := 5540198400) (p := 509) (r := 1) (by decide) h1228 (fun _ => h1219)
  have h1230 := advance_search (n := 2780823717) (s := 5540198400) (p := 505) (r := 1) h1229
  have h1231 := split_prime (n := 2780823717) (s := 5540198400) (p := 503) (r := 1) (by decide) h1230 (fun _ => h1218)
  have h1232 := advance_search (n := 2780823717) (s := 5540198400) (p := 501) (r := 1) h1231
  have h1233 := split_prime (n := 2780823717) (s := 5540198400) (p := 499) (r := 1) (by decide) h1232 (fun _ => h1217)
  have h1234 := advance_search (n := 2780823717) (s := 5540198400) (p := 493) (r := 1) h1233
  have h1235 := split_prime (n := 2780823717) (s := 5540198400) (p := 491) (r := 1) (by decide) h1234 (fun _ => h1216)
  have h1236 := advance_search (n := 2780823717) (s := 5540198400) (p := 489) (r := 1) h1235
  have h1237 := split_prime (n := 2780823717) (s := 5540198400) (p := 487) (r := 1) (by decide) h1236 (fun _ => h1215)
  have h1238 := advance_search (n := 2780823717) (s := 5540198400) (p := 481) (r := 1) h1237
  have h1239 := split_prime (n := 2780823717) (s := 5540198400) (p := 479) (r := 1) (by decide) h1238 (fun _ => h1214)
  have h1240 := advance_search (n := 2780823717) (s := 5540198400) (p := 469) (r := 1) h1239
  have h1241 := split_prime (n := 2780823717) (s := 5540198400) (p := 467) (r := 1) (by decide) h1240 (fun _ => h1213)
  have h1242 := advance_search (n := 2780823717) (s := 5540198400) (p := 465) (r := 1) h1241
  have h1243 := split_prime (n := 2780823717) (s := 5540198400) (p := 463) (r := 1) (by decide) h1242 (fun _ => h1212)
  have h1244 := split_prime (n := 2780823717) (s := 5540198400) (p := 461) (r := 1) (by decide) h1243 (fun _ => h1211)
  have h1245 := advance_search (n := 2780823717) (s := 5540198400) (p := 459) (r := 1) h1244
  have h1246 := split_prime (n := 2780823717) (s := 5540198400) (p := 457) (r := 1) (by decide) h1245 (fun _ => h1210)
  have h1247 := advance_search (n := 2780823717) (s := 5540198400) (p := 451) (r := 1) h1246
  have h1248 := split_prime (n := 2780823717) (s := 5540198400) (p := 449) (r := 1) (by decide) h1247 (fun _ => h1209)
  have h1249 := advance_search (n := 2780823717) (s := 5540198400) (p := 445) (r := 1) h1248
  have h1250 := split_prime (n := 2780823717) (s := 5540198400) (p := 443) (r := 1) (by decide) h1249 (fun _ => h1208)
  have h1251 := advance_search (n := 2780823717) (s := 5540198400) (p := 441) (r := 1) h1250
  have h1252 := split_prime (n := 2780823717) (s := 5540198400) (p := 439) (r := 1) (by decide) h1251 (fun _ => h1207)
  have h1253 := advance_search (n := 2780823717) (s := 5540198400) (p := 435) (r := 1) h1252
  have h1254 := split_prime (n := 2780823717) (s := 5540198400) (p := 433) (r := 1) (by decide) h1253 (fun _ => h1206)
  have h1255 := split_prime (n := 2780823717) (s := 5540198400) (p := 431) (r := 1) (by decide) h1254 (fun _ => h1205)
  have h1256 := advance_search (n := 2780823717) (s := 5540198400) (p := 423) (r := 1) h1255
  have h1257 := split_prime (n := 2780823717) (s := 5540198400) (p := 421) (r := 1) (by decide) h1256 (fun _ => h1204)
  have h1258 := split_prime (n := 2780823717) (s := 5540198400) (p := 419) (r := 1) (by decide) h1257 (fun _ => h1203)
  have h1259 := advance_search (n := 2780823717) (s := 5540198400) (p := 411) (r := 1) h1258
  have h1260 := split_prime (n := 2780823717) (s := 5540198400) (p := 409) (r := 1) (by decide) h1259 (fun _ => h1202)
  have h1261 := advance_search (n := 2780823717) (s := 5540198400) (p := 403) (r := 1) h1260
  have h1262 := split_prime (n := 2780823717) (s := 5540198400) (p := 401) (r := 1) (by decide) h1261 (fun _ => h1201)
  have h1263 := advance_search (n := 2780823717) (s := 5540198400) (p := 399) (r := 1) h1262
  have h1264 := split_prime (n := 2780823717) (s := 5540198400) (p := 397) (r := 1) (by decide) h1263 (fun _ => h1200)
  have h1265 := advance_search (n := 2780823717) (s := 5540198400) (p := 391) (r := 1) h1264
  have h1266 := split_prime (n := 2780823717) (s := 5540198400) (p := 389) (r := 1) (by decide) h1265 (fun _ => h1199)
  have h1267 := advance_search (n := 2780823717) (s := 5540198400) (p := 385) (r := 1) h1266
  have h1268 := split_prime (n := 2780823717) (s := 5540198400) (p := 383) (r := 1) (by decide) h1267 (fun _ => h1198)
  have h1269 := advance_search (n := 2780823717) (s := 5540198400) (p := 381) (r := 1) h1268
  have h1270 := split_prime (n := 2780823717) (s := 5540198400) (p := 379) (r := 1) (by decide) h1269 (fun _ => h1197)
  have h1271 := advance_search (n := 2780823717) (s := 5540198400) (p := 375) (r := 1) h1270
  have h1272 := split_prime (n := 2780823717) (s := 5540198400) (p := 373) (r := 1) (by decide) h1271 (fun _ => h1196)
  have h1273 := advance_search (n := 2780823717) (s := 5540198400) (p := 369) (r := 1) h1272
  have h1274 := split_prime (n := 2780823717) (s := 5540198400) (p := 367) (r := 1) (by decide) h1273 (fun _ => h1195)
  have h1275 := advance_search (n := 2780823717) (s := 5540198400) (p := 361) (r := 1) h1274
  have h1276 := split_prime (n := 2780823717) (s := 5540198400) (p := 359) (r := 1) (by decide) h1275 (fun _ => h1194)
  have h1277 := advance_search (n := 2780823717) (s := 5540198400) (p := 355) (r := 1) h1276
  have h1278 := split_prime (n := 2780823717) (s := 5540198400) (p := 353) (r := 1) (by decide) h1277 (fun _ => h1193)
  have h1279 := advance_search (n := 2780823717) (s := 5540198400) (p := 351) (r := 1) h1278
  have h1280 := split_prime (n := 2780823717) (s := 5540198400) (p := 349) (r := 1) (by decide) h1279 (fun _ => h1192)
  have h1281 := split_prime (n := 2780823717) (s := 5540198400) (p := 347) (r := 1) (by decide) h1280 (fun _ => h1191)
  have h1282 := advance_search (n := 2780823717) (s := 5540198400) (p := 339) (r := 1) h1281
  have h1283 := split_prime (n := 2780823717) (s := 5540198400) (p := 337) (r := 1) (by decide) h1282 (fun _ => h1190)
  have h1284 := advance_search (n := 2780823717) (s := 5540198400) (p := 333) (r := 1) h1283
  have h1285 := split_prime (n := 2780823717) (s := 5540198400) (p := 331) (r := 1) (by decide) h1284 (fun _ => h1189)
  have h1286 := advance_search (n := 2780823717) (s := 5540198400) (p := 319) (r := 1) h1285
  have h1287 := split_prime (n := 2780823717) (s := 5540198400) (p := 317) (r := 1) (by decide) h1286 (fun _ => h1188)
  have h1288 := advance_search (n := 2780823717) (s := 5540198400) (p := 315) (r := 1) h1287
  have h1289 := split_prime (n := 2780823717) (s := 5540198400) (p := 313) (r := 1) (by decide) h1288 (fun _ => h1187)
  have h1290 := split_prime (n := 2780823717) (s := 5540198400) (p := 311) (r := 1) (by decide) h1289 (fun _ => h1186)
  have h1291 := advance_search (n := 2780823717) (s := 5540198400) (p := 309) (r := 1) h1290
  have h1292 := split_prime (n := 2780823717) (s := 5540198400) (p := 307) (r := 1) (by decide) h1291 (fun _ => h1185)
  have h1293 := advance_search (n := 2780823717) (s := 5540198400) (p := 295) (r := 1) h1292
  have h1294 := split_prime (n := 2780823717) (s := 5540198400) (p := 293) (r := 1) (by decide) h1293 (fun _ => h1184)
  have h1295 := advance_search (n := 2780823717) (s := 5540198400) (p := 285) (r := 1) h1294
  have h1296 := split_prime (n := 2780823717) (s := 5540198400) (p := 283) (r := 1) (by decide) h1295 (fun _ => h1183)
  have h1297 := split_prime (n := 2780823717) (s := 5540198400) (p := 281) (r := 1) (by decide) h1296 (fun _ => h1182)
  have h1298 := advance_search (n := 2780823717) (s := 5540198400) (p := 279) (r := 1) h1297
  have h1299 := split_prime (n := 2780823717) (s := 5540198400) (p := 277) (r := 1) (by decide) h1298 (fun _ => h1181)
  have h1300 := advance_search (n := 2780823717) (s := 5540198400) (p := 273) (r := 1) h1299
  have h1301 := split_prime (n := 2780823717) (s := 5540198400) (p := 271) (r := 1) (by decide) h1300 (fun _ => h1180)
  have h1302 := split_prime (n := 2780823717) (s := 5540198400) (p := 269) (r := 1) (by decide) h1301 (fun _ => h1179)
  have h1303 := advance_search (n := 2780823717) (s := 5540198400) (p := 265) (r := 1) h1302
  have h1304 := split_prime (n := 2780823717) (s := 5540198400) (p := 263) (r := 1) (by decide) h1303 (fun _ => h1178)
  have h1305 := advance_search (n := 2780823717) (s := 5540198400) (p := 259) (r := 1) h1304
  have h1306 := split_jump (n := 2780823717) (s := 5540198400) (p := 45) (B := 257) (r := 1) (by decide) (by decide) h1305
  have h1307 := power 64670319 125913600 43 2 2 (by decide +kernel)
  have h1308 := split_power (n := 64670319) (s := 125913600) (p := 43) (e := 1) (r := 2) h1306 h1307
  have h1309 := power 64670319 125913600 47 1 2 (by decide +kernel)
  have h1310 := power 64670319 125913600 53 1 2 (by decide +kernel)
  have h1311 := power 64670319 125913600 59 1 2 (by decide +kernel)
  have h1312 := scan 3944889459 7806643200 97 2 (by decide +kernel)
  have h1313 := advance_search (n := 3944889459) (s := 7806643200) (p := 95) (r := 1) h1312
  have h1314 := split_jump (n := 3944889459) (s := 7806643200) (p := 63) (B := 93) (r := 1) (by decide) (by decide) h1313
  have h1315 := power 64670319 125913600 61 2 2 (by decide +kernel)
  have h1316 := split_power (n := 64670319) (s := 125913600) (p := 61) (e := 1) (r := 2) h1314 h1315
  have h1317 := power 64670319 125913600 67 1 2 (by decide +kernel)
  have h1318 := power 64670319 125913600 71 1 2 (by decide +kernel)
  have h1319 := power 64670319 125913600 73 1 2 (by decide +kernel)
  have h1320 := power 64670319 125913600 79 1 2 (by decide +kernel)
  have h1321 := scan 64670319 125913600 81 3 (by decide +kernel)
  have h1322 := split_prime (n := 64670319) (s := 125913600) (p := 79) (r := 2) (by decide) h1321 (fun _ => h1320)
  have h1323 := advance_search (n := 64670319) (s := 125913600) (p := 75) (r := 2) h1322
  have h1324 := split_prime (n := 64670319) (s := 125913600) (p := 73) (r := 2) (by decide) h1323 (fun _ => h1319)
  have h1325 := split_prime (n := 64670319) (s := 125913600) (p := 71) (r := 2) (by decide) h1324 (fun _ => h1318)
  have h1326 := advance_search (n := 64670319) (s := 125913600) (p := 69) (r := 2) h1325
  have h1327 := split_prime (n := 64670319) (s := 125913600) (p := 67) (r := 2) (by decide) h1326 (fun _ => h1317)
  have h1328 := advance_search (n := 64670319) (s := 125913600) (p := 63) (r := 2) h1327
  have h1329 := split_prime (n := 64670319) (s := 125913600) (p := 61) (r := 2) (by decide) h1328 (fun _ => h1316)
  have h1330 := split_prime (n := 64670319) (s := 125913600) (p := 59) (r := 2) (by decide) h1329 (fun _ => h1311)
  have h1331 := advance_search (n := 64670319) (s := 125913600) (p := 55) (r := 2) h1330
  have h1332 := split_prime (n := 64670319) (s := 125913600) (p := 53) (r := 2) (by decide) h1331 (fun _ => h1310)
  have h1333 := advance_search (n := 64670319) (s := 125913600) (p := 49) (r := 2) h1332
  have h1334 := split_prime (n := 64670319) (s := 125913600) (p := 47) (r := 2) (by decide) h1333 (fun _ => h1309)
  have h1335 := advance_search (n := 64670319) (s := 125913600) (p := 45) (r := 2) h1334
  have h1336 := split_prime (n := 64670319) (s := 125913600) (p := 43) (r := 2) (by decide) h1335 (fun _ => h1308)
  have h1337 := split_prime (n := 64670319) (s := 125913600) (p := 41) (r := 2) (by decide) h1336 (fun _ => h1177)
  have h1338 := advance_search (n := 64670319) (s := 125913600) (p := 39) (r := 2) h1337
  have h1339 := split_prime (n := 64670319) (s := 125913600) (p := 37) (r := 2) (by decide) h1338 (fun _ => h1176)
  have h1340 := split_jump (n := 64670319) (s := 125913600) (p := 31) (B := 35) (r := 2) (by decide) (by decide) h1339
  have h1341 := power 1875439251 3655691520 41 1 2 (by decide +kernel)
  have h1342 := power 1875439251 3655691520 43 1 2 (by decide +kernel)
  have h1343 := power 1875439251 3655691520 47 1 2 (by decide +kernel)
  have h1344 := power 1875439251 3655691520 53 1 2 (by decide +kernel)
  have h1345 := power 1875439251 3655691520 59 1 2 (by decide +kernel)
  have h1346 := power 1875439251 3655691520 61 1 2 (by decide +kernel)
  have h1347 := power 1875439251 3655691520 67 1 2 (by decide +kernel)
  have h1348 := power 1875439251 3655691520 71 1 2 (by decide +kernel)
  have h1349 := power 1875439251 3655691520 73 1 2 (by decide +kernel)
  have h1350 := power 1875439251 3655691520 79 1 2 (by decide +kernel)
  have h1351 := scan 1875439251 3655691520 81 3 (by decide +kernel)
  have h1352 := split_prime (n := 1875439251) (s := 3655691520) (p := 79) (r := 2) (by decide) h1351 (fun _ => h1350)
  have h1353 := advance_search (n := 1875439251) (s := 3655691520) (p := 75) (r := 2) h1352
  have h1354 := split_prime (n := 1875439251) (s := 3655691520) (p := 73) (r := 2) (by decide) h1353 (fun _ => h1349)
  have h1355 := split_prime (n := 1875439251) (s := 3655691520) (p := 71) (r := 2) (by decide) h1354 (fun _ => h1348)
  have h1356 := advance_search (n := 1875439251) (s := 3655691520) (p := 69) (r := 2) h1355
  have h1357 := split_prime (n := 1875439251) (s := 3655691520) (p := 67) (r := 2) (by decide) h1356 (fun _ => h1347)
  have h1358 := advance_search (n := 1875439251) (s := 3655691520) (p := 63) (r := 2) h1357
  have h1359 := split_prime (n := 1875439251) (s := 3655691520) (p := 61) (r := 2) (by decide) h1358 (fun _ => h1346)
  have h1360 := split_prime (n := 1875439251) (s := 3655691520) (p := 59) (r := 2) (by decide) h1359 (fun _ => h1345)
  have h1361 := advance_search (n := 1875439251) (s := 3655691520) (p := 55) (r := 2) h1360
  have h1362 := split_prime (n := 1875439251) (s := 3655691520) (p := 53) (r := 2) (by decide) h1361 (fun _ => h1344)
  have h1363 := advance_search (n := 1875439251) (s := 3655691520) (p := 49) (r := 2) h1362
  have h1364 := split_prime (n := 1875439251) (s := 3655691520) (p := 47) (r := 2) (by decide) h1363 (fun _ => h1343)
  have h1365 := advance_search (n := 1875439251) (s := 3655691520) (p := 45) (r := 2) h1364
  have h1366 := split_prime (n := 1875439251) (s := 3655691520) (p := 43) (r := 2) (by decide) h1365 (fun _ => h1342)
  have h1367 := split_prime (n := 1875439251) (s := 3655691520) (p := 41) (r := 2) (by decide) h1366 (fun _ => h1341)
  have h1368 := advance_search (n := 1875439251) (s := 3655691520) (p := 39) (r := 2) h1367
  have h1369 := split_jump (n := 1875439251) (s := 3655691520) (p := 31) (B := 37) (r := 2) (by decide) (by decide) h1368
  have h1370 := power 2230011 4197120 29 3 3 (by decide +kernel)
  have h1371 := split_power (n := 2230011) (s := 4197120) (p := 29) (e := 2) (r := 3) h1369 h1370
  have h1372 := split_power (n := 2230011) (s := 4197120) (p := 29) (e := 1) (r := 3) h1340 h1371
  have h1373 := power 69130341 134307840 37 1 2 (by decide +kernel)
  have h1374 := power 69130341 134307840 41 1 2 (by decide +kernel)
  have h1375 := power 2972604663 5909544960 167 1 1 (by decide +kernel)
  have h1376 := power 2972604663 5909544960 173 1 1 (by decide +kernel)
  have h1377 := power 2972604663 5909544960 179 1 1 (by decide +kernel)
  have h1378 := power 2972604663 5909544960 181 1 1 (by decide +kernel)
  have h1379 := power 2972604663 5909544960 191 1 1 (by decide +kernel)
  have h1380 := power 2972604663 5909544960 193 1 1 (by decide +kernel)
  have h1381 := power 2972604663 5909544960 197 1 1 (by decide +kernel)
  have h1382 := power 2972604663 5909544960 199 1 1 (by decide +kernel)
  have h1383 := power 2972604663 5909544960 211 1 1 (by decide +kernel)
  have h1384 := power 2972604663 5909544960 223 1 1 (by decide +kernel)
  have h1385 := power 2972604663 5909544960 227 1 1 (by decide +kernel)
  have h1386 := power 2972604663 5909544960 229 1 1 (by decide +kernel)
  have h1387 := power 2972604663 5909544960 233 1 1 (by decide +kernel)
  have h1388 := power 2972604663 5909544960 239 1 1 (by decide +kernel)
  have h1389 := power 2972604663 5909544960 241 1 1 (by decide +kernel)
  have h1390 := power 2972604663 5909544960 251 1 1 (by decide +kernel)
  have h1391 := power 2972604663 5909544960 257 1 1 (by decide +kernel)
  have h1392 := power 2972604663 5909544960 263 1 1 (by decide +kernel)
  have h1393 := power 2972604663 5909544960 269 1 1 (by decide +kernel)
  have h1394 := power 2972604663 5909544960 271 1 1 (by decide +kernel)
  have h1395 := power 2972604663 5909544960 277 1 1 (by decide +kernel)
  have h1396 := power 2972604663 5909544960 281 1 1 (by decide +kernel)
  have h1397 := power 2972604663 5909544960 283 1 1 (by decide +kernel)
  have h1398 := power 2972604663 5909544960 293 1 1 (by decide +kernel)
  have h1399 := power 2972604663 5909544960 307 1 1 (by decide +kernel)
  have h1400 := power 2972604663 5909544960 311 1 1 (by decide +kernel)
  have h1401 := power 2972604663 5909544960 313 1 1 (by decide +kernel)
  have h1402 := power 2972604663 5909544960 317 1 1 (by decide +kernel)
  have h1403 := power 2972604663 5909544960 331 1 1 (by decide +kernel)
  have h1404 := power 2972604663 5909544960 337 1 1 (by decide +kernel)
  have h1405 := scan 2972604663 5909544960 339 2 (by decide +kernel)
  have h1406 := split_prime (n := 2972604663) (s := 5909544960) (p := 337) (r := 1) (by decide) h1405 (fun _ => h1404)
  have h1407 := advance_search (n := 2972604663) (s := 5909544960) (p := 333) (r := 1) h1406
  have h1408 := split_prime (n := 2972604663) (s := 5909544960) (p := 331) (r := 1) (by decide) h1407 (fun _ => h1403)
  have h1409 := advance_search (n := 2972604663) (s := 5909544960) (p := 319) (r := 1) h1408
  have h1410 := split_prime (n := 2972604663) (s := 5909544960) (p := 317) (r := 1) (by decide) h1409 (fun _ => h1402)
  have h1411 := advance_search (n := 2972604663) (s := 5909544960) (p := 315) (r := 1) h1410
  have h1412 := split_prime (n := 2972604663) (s := 5909544960) (p := 313) (r := 1) (by decide) h1411 (fun _ => h1401)
  have h1413 := split_prime (n := 2972604663) (s := 5909544960) (p := 311) (r := 1) (by decide) h1412 (fun _ => h1400)
  have h1414 := advance_search (n := 2972604663) (s := 5909544960) (p := 309) (r := 1) h1413
  have h1415 := split_prime (n := 2972604663) (s := 5909544960) (p := 307) (r := 1) (by decide) h1414 (fun _ => h1399)
  have h1416 := advance_search (n := 2972604663) (s := 5909544960) (p := 295) (r := 1) h1415
  have h1417 := split_prime (n := 2972604663) (s := 5909544960) (p := 293) (r := 1) (by decide) h1416 (fun _ => h1398)
  have h1418 := advance_search (n := 2972604663) (s := 5909544960) (p := 285) (r := 1) h1417
  have h1419 := split_prime (n := 2972604663) (s := 5909544960) (p := 283) (r := 1) (by decide) h1418 (fun _ => h1397)
  have h1420 := split_prime (n := 2972604663) (s := 5909544960) (p := 281) (r := 1) (by decide) h1419 (fun _ => h1396)
  have h1421 := advance_search (n := 2972604663) (s := 5909544960) (p := 279) (r := 1) h1420
  have h1422 := split_prime (n := 2972604663) (s := 5909544960) (p := 277) (r := 1) (by decide) h1421 (fun _ => h1395)
  have h1423 := advance_search (n := 2972604663) (s := 5909544960) (p := 273) (r := 1) h1422
  have h1424 := split_prime (n := 2972604663) (s := 5909544960) (p := 271) (r := 1) (by decide) h1423 (fun _ => h1394)
  have h1425 := split_prime (n := 2972604663) (s := 5909544960) (p := 269) (r := 1) (by decide) h1424 (fun _ => h1393)
  have h1426 := advance_search (n := 2972604663) (s := 5909544960) (p := 265) (r := 1) h1425
  have h1427 := split_prime (n := 2972604663) (s := 5909544960) (p := 263) (r := 1) (by decide) h1426 (fun _ => h1392)
  have h1428 := advance_search (n := 2972604663) (s := 5909544960) (p := 259) (r := 1) h1427
  have h1429 := split_prime (n := 2972604663) (s := 5909544960) (p := 257) (r := 1) (by decide) h1428 (fun _ => h1391)
  have h1430 := advance_search (n := 2972604663) (s := 5909544960) (p := 253) (r := 1) h1429
  have h1431 := split_prime (n := 2972604663) (s := 5909544960) (p := 251) (r := 1) (by decide) h1430 (fun _ => h1390)
  have h1432 := advance_search (n := 2972604663) (s := 5909544960) (p := 243) (r := 1) h1431
  have h1433 := split_prime (n := 2972604663) (s := 5909544960) (p := 241) (r := 1) (by decide) h1432 (fun _ => h1389)
  have h1434 := split_prime (n := 2972604663) (s := 5909544960) (p := 239) (r := 1) (by decide) h1433 (fun _ => h1388)
  have h1435 := advance_search (n := 2972604663) (s := 5909544960) (p := 235) (r := 1) h1434
  have h1436 := split_prime (n := 2972604663) (s := 5909544960) (p := 233) (r := 1) (by decide) h1435 (fun _ => h1387)
  have h1437 := advance_search (n := 2972604663) (s := 5909544960) (p := 231) (r := 1) h1436
  have h1438 := split_prime (n := 2972604663) (s := 5909544960) (p := 229) (r := 1) (by decide) h1437 (fun _ => h1386)
  have h1439 := split_prime (n := 2972604663) (s := 5909544960) (p := 227) (r := 1) (by decide) h1438 (fun _ => h1385)
  have h1440 := advance_search (n := 2972604663) (s := 5909544960) (p := 225) (r := 1) h1439
  have h1441 := split_prime (n := 2972604663) (s := 5909544960) (p := 223) (r := 1) (by decide) h1440 (fun _ => h1384)
  have h1442 := advance_search (n := 2972604663) (s := 5909544960) (p := 213) (r := 1) h1441
  have h1443 := split_prime (n := 2972604663) (s := 5909544960) (p := 211) (r := 1) (by decide) h1442 (fun _ => h1383)
  have h1444 := advance_search (n := 2972604663) (s := 5909544960) (p := 201) (r := 1) h1443
  have h1445 := split_prime (n := 2972604663) (s := 5909544960) (p := 199) (r := 1) (by decide) h1444 (fun _ => h1382)
  have h1446 := split_prime (n := 2972604663) (s := 5909544960) (p := 197) (r := 1) (by decide) h1445 (fun _ => h1381)
  have h1447 := advance_search (n := 2972604663) (s := 5909544960) (p := 195) (r := 1) h1446
  have h1448 := split_prime (n := 2972604663) (s := 5909544960) (p := 193) (r := 1) (by decide) h1447 (fun _ => h1380)
  have h1449 := split_prime (n := 2972604663) (s := 5909544960) (p := 191) (r := 1) (by decide) h1448 (fun _ => h1379)
  have h1450 := advance_search (n := 2972604663) (s := 5909544960) (p := 183) (r := 1) h1449
  have h1451 := split_prime (n := 2972604663) (s := 5909544960) (p := 181) (r := 1) (by decide) h1450 (fun _ => h1378)
  have h1452 := split_prime (n := 2972604663) (s := 5909544960) (p := 179) (r := 1) (by decide) h1451 (fun _ => h1377)
  have h1453 := advance_search (n := 2972604663) (s := 5909544960) (p := 175) (r := 1) h1452
  have h1454 := split_prime (n := 2972604663) (s := 5909544960) (p := 173) (r := 1) (by decide) h1453 (fun _ => h1376)
  have h1455 := advance_search (n := 2972604663) (s := 5909544960) (p := 169) (r := 1) h1454
  have h1456 := split_prime (n := 2972604663) (s := 5909544960) (p := 167) (r := 1) (by decide) h1455 (fun _ => h1375)
  have h1457 := split_jump (n := 2972604663) (s := 5909544960) (p := 45) (B := 165) (r := 1) (by decide) (by decide) h1456
  have h1458 := power 69130341 134307840 43 2 2 (by decide +kernel)
  have h1459 := split_power (n := 69130341) (s := 134307840) (p := 43) (e := 1) (r := 2) h1457 h1458
  have h1460 := power 3249126027 6446776320 127 1 1 (by decide +kernel)
  have h1461 := power 3249126027 6446776320 131 1 1 (by decide +kernel)
  have h1462 := power 3249126027 6446776320 137 1 1 (by decide +kernel)
  have h1463 := power 3249126027 6446776320 139 1 1 (by decide +kernel)
  have h1464 := power 3249126027 6446776320 149 1 1 (by decide +kernel)
  have h1465 := power 3249126027 6446776320 151 1 1 (by decide +kernel)
  have h1466 := power 3249126027 6446776320 157 1 1 (by decide +kernel)
  have h1467 := power 3249126027 6446776320 163 1 1 (by decide +kernel)
  have h1468 := scan 3249126027 6446776320 165 2 (by decide +kernel)
  have h1469 := split_prime (n := 3249126027) (s := 6446776320) (p := 163) (r := 1) (by decide) h1468 (fun _ => h1467)
  have h1470 := advance_search (n := 3249126027) (s := 6446776320) (p := 159) (r := 1) h1469
  have h1471 := split_prime (n := 3249126027) (s := 6446776320) (p := 157) (r := 1) (by decide) h1470 (fun _ => h1466)
  have h1472 := advance_search (n := 3249126027) (s := 6446776320) (p := 153) (r := 1) h1471
  have h1473 := split_prime (n := 3249126027) (s := 6446776320) (p := 151) (r := 1) (by decide) h1472 (fun _ => h1465)
  have h1474 := split_prime (n := 3249126027) (s := 6446776320) (p := 149) (r := 1) (by decide) h1473 (fun _ => h1464)
  have h1475 := advance_search (n := 3249126027) (s := 6446776320) (p := 141) (r := 1) h1474
  have h1476 := split_prime (n := 3249126027) (s := 6446776320) (p := 139) (r := 1) (by decide) h1475 (fun _ => h1463)
  have h1477 := split_prime (n := 3249126027) (s := 6446776320) (p := 137) (r := 1) (by decide) h1476 (fun _ => h1462)
  have h1478 := advance_search (n := 3249126027) (s := 6446776320) (p := 133) (r := 1) h1477
  have h1479 := split_prime (n := 3249126027) (s := 6446776320) (p := 131) (r := 1) (by decide) h1478 (fun _ => h1461)
  have h1480 := advance_search (n := 3249126027) (s := 6446776320) (p := 129) (r := 1) h1479
  have h1481 := split_prime (n := 3249126027) (s := 6446776320) (p := 127) (r := 1) (by decide) h1480 (fun _ => h1460)
  have h1482 := split_jump (n := 3249126027) (s := 6446776320) (p := 49) (B := 125) (r := 1) (by decide) (by decide) h1481
  have h1483 := power 69130341 134307840 47 2 2 (by decide +kernel)
  have h1484 := split_power (n := 69130341) (s := 134307840) (p := 47) (e := 1) (r := 2) h1482 h1483
  have h1485 := power 69130341 134307840 53 1 2 (by decide +kernel)
  have h1486 := scan 4078690119 8058470400 61 2 (by decide +kernel)
  have h1487 := power 69130341 134307840 59 2 2 (by decide +kernel)
  have h1488 := split_power (n := 69130341) (s := 134307840) (p := 59) (e := 1) (r := 2) h1486 h1487
  have h1489 := power 69130341 134307840 61 1 2 (by decide +kernel)
  have h1490 := power 4631732847 9132933120 71 1 1 (by decide +kernel)
  have h1491 := power 4631732847 9132933120 73 1 1 (by decide +kernel)
  have h1492 := power 4631732847 9132933120 79 1 1 (by decide +kernel)
  have h1493 := scan 4631732847 9132933120 81 2 (by decide +kernel)
  have h1494 := split_prime (n := 4631732847) (s := 9132933120) (p := 79) (r := 1) (by decide) h1493 (fun _ => h1492)
  have h1495 := advance_search (n := 4631732847) (s := 9132933120) (p := 75) (r := 1) h1494
  have h1496 := split_prime (n := 4631732847) (s := 9132933120) (p := 73) (r := 1) (by decide) h1495 (fun _ => h1491)
  have h1497 := split_prime (n := 4631732847) (s := 9132933120) (p := 71) (r := 1) (by decide) h1496 (fun _ => h1490)
  have h1498 := split_jump (n := 4631732847) (s := 9132933120) (p := 69) (B := 69) (r := 1) (by decide) (by decide) h1497
  have h1499 := power 69130341 134307840 67 2 2 (by decide +kernel)
  have h1500 := split_power (n := 69130341) (s := 134307840) (p := 67) (e := 1) (r := 2) h1498 h1499
  have h1501 := power 69130341 134307840 71 1 2 (by decide +kernel)
  have h1502 := scan 5046514893 9938780160 75 2 (by decide +kernel)
  have h1503 := power 69130341 134307840 73 2 2 (by decide +kernel)
  have h1504 := split_power (n := 69130341) (s := 134307840) (p := 73) (e := 1) (r := 2) h1502 h1503
  have h1505 := power 69130341 134307840 79 1 2 (by decide +kernel)
  have h1506 := power 69130341 134307840 83 1 2 (by decide +kernel)
  have h1507 := power 69130341 134307840 89 1 2 (by decide +kernel)
  have h1508 := scan 69130341 134307840 91 3 (by decide +kernel)
  have h1509 := split_prime (n := 69130341) (s := 134307840) (p := 89) (r := 2) (by decide) h1508 (fun _ => h1507)
  have h1510 := advance_search (n := 69130341) (s := 134307840) (p := 85) (r := 2) h1509
  have h1511 := split_prime (n := 69130341) (s := 134307840) (p := 83) (r := 2) (by decide) h1510 (fun _ => h1506)
  have h1512 := advance_search (n := 69130341) (s := 134307840) (p := 81) (r := 2) h1511
  have h1513 := split_prime (n := 69130341) (s := 134307840) (p := 79) (r := 2) (by decide) h1512 (fun _ => h1505)
  have h1514 := advance_search (n := 69130341) (s := 134307840) (p := 75) (r := 2) h1513
  have h1515 := split_prime (n := 69130341) (s := 134307840) (p := 73) (r := 2) (by decide) h1514 (fun _ => h1504)
  have h1516 := split_prime (n := 69130341) (s := 134307840) (p := 71) (r := 2) (by decide) h1515 (fun _ => h1501)
  have h1517 := advance_search (n := 69130341) (s := 134307840) (p := 69) (r := 2) h1516
  have h1518 := split_prime (n := 69130341) (s := 134307840) (p := 67) (r := 2) (by decide) h1517 (fun _ => h1500)
  have h1519 := advance_search (n := 69130341) (s := 134307840) (p := 63) (r := 2) h1518
  have h1520 := split_prime (n := 69130341) (s := 134307840) (p := 61) (r := 2) (by decide) h1519 (fun _ => h1489)
  have h1521 := split_prime (n := 69130341) (s := 134307840) (p := 59) (r := 2) (by decide) h1520 (fun _ => h1488)
  have h1522 := advance_search (n := 69130341) (s := 134307840) (p := 55) (r := 2) h1521
  have h1523 := split_prime (n := 69130341) (s := 134307840) (p := 53) (r := 2) (by decide) h1522 (fun _ => h1485)
  have h1524 := advance_search (n := 69130341) (s := 134307840) (p := 49) (r := 2) h1523
  have h1525 := split_prime (n := 69130341) (s := 134307840) (p := 47) (r := 2) (by decide) h1524 (fun _ => h1484)
  have h1526 := advance_search (n := 69130341) (s := 134307840) (p := 45) (r := 2) h1525
  have h1527 := split_prime (n := 69130341) (s := 134307840) (p := 43) (r := 2) (by decide) h1526 (fun _ => h1459)
  have h1528 := split_prime (n := 69130341) (s := 134307840) (p := 41) (r := 2) (by decide) h1527 (fun _ => h1374)
  have h1529 := advance_search (n := 69130341) (s := 134307840) (p := 39) (r := 2) h1528
  have h1530 := split_prime (n := 69130341) (s := 134307840) (p := 37) (r := 2) (by decide) h1529 (fun _ => h1373)
  have h1531 := advance_search (n := 69130341) (s := 134307840) (p := 35) (r := 2) h1530
  have h1532 := split_jump (n := 69130341) (s := 134307840) (p := 33) (B := 33) (r := 2) (by decide) (by decide) h1531
  have h1533 := power 2143040571 4167740160 37 1 2 (by decide +kernel)
  have h1534 := power 2143040571 4167740160 41 1 2 (by decide +kernel)
  have h1535 := power 2143040571 4167740160 43 1 2 (by decide +kernel)
  have h1536 := power 2143040571 4167740160 47 1 2 (by decide +kernel)
  have h1537 := power 2143040571 4167740160 53 1 2 (by decide +kernel)
  have h1538 := power 2143040571 4167740160 59 1 2 (by decide +kernel)
  have h1539 := power 2143040571 4167740160 61 1 2 (by decide +kernel)
  have h1540 := power 2143040571 4167740160 67 1 2 (by decide +kernel)
  have h1541 := scan 2143040571 4167740160 69 3 (by decide +kernel)
  have h1542 := split_prime (n := 2143040571) (s := 4167740160) (p := 67) (r := 2) (by decide) h1541 (fun _ => h1540)
  have h1543 := advance_search (n := 2143040571) (s := 4167740160) (p := 63) (r := 2) h1542
  have h1544 := split_prime (n := 2143040571) (s := 4167740160) (p := 61) (r := 2) (by decide) h1543 (fun _ => h1539)
  have h1545 := split_prime (n := 2143040571) (s := 4167740160) (p := 59) (r := 2) (by decide) h1544 (fun _ => h1538)
  have h1546 := advance_search (n := 2143040571) (s := 4167740160) (p := 55) (r := 2) h1545
  have h1547 := split_prime (n := 2143040571) (s := 4167740160) (p := 53) (r := 2) (by decide) h1546 (fun _ => h1537)
  have h1548 := advance_search (n := 2143040571) (s := 4167740160) (p := 49) (r := 2) h1547
  have h1549 := split_prime (n := 2143040571) (s := 4167740160) (p := 47) (r := 2) (by decide) h1548 (fun _ => h1536)
  have h1550 := advance_search (n := 2143040571) (s := 4167740160) (p := 45) (r := 2) h1549
  have h1551 := split_prime (n := 2143040571) (s := 4167740160) (p := 43) (r := 2) (by decide) h1550 (fun _ => h1535)
  have h1552 := split_prime (n := 2143040571) (s := 4167740160) (p := 41) (r := 2) (by decide) h1551 (fun _ => h1534)
  have h1553 := advance_search (n := 2143040571) (s := 4167740160) (p := 39) (r := 2) h1552
  have h1554 := split_prime (n := 2143040571) (s := 4167740160) (p := 37) (r := 2) (by decide) h1553 (fun _ => h1533)
  have h1555 := split_jump (n := 2143040571) (s := 4167740160) (p := 33) (B := 35) (r := 2) (by decide) (by decide) h1554
  have h1556 := power 2230011 4197120 31 3 3 (by decide +kernel)
  have h1557 := split_power (n := 2230011) (s := 4197120) (p := 31) (e := 2) (r := 3) h1555 h1556
  have h1558 := split_power (n := 2230011) (s := 4197120) (p := 31) (e := 1) (r := 3) h1532 h1557
  have h1559 := power 2230011 4197120 37 1 3 (by decide +kernel)
  have h1560 := scan 91430451 176279040 43 3 (by decide +kernel)
  have h1561 := power 3748648491 7231637760 43 1 2 (by decide +kernel)
  have h1562 := power 3748648491 7231637760 47 1 2 (by decide +kernel)
  have h1563 := power 3748648491 7231637760 53 1 2 (by decide +kernel)
  have h1564 := power 3748648491 7231637760 59 1 2 (by decide +kernel)
  have h1565 := scan 3748648491 7231637760 61 3 (by decide +kernel)
  have h1566 := split_prime (n := 3748648491) (s := 7231637760) (p := 59) (r := 2) (by decide) h1565 (fun _ => h1564)
  have h1567 := advance_search (n := 3748648491) (s := 7231637760) (p := 55) (r := 2) h1566
  have h1568 := split_prime (n := 3748648491) (s := 7231637760) (p := 53) (r := 2) (by decide) h1567 (fun _ => h1563)
  have h1569 := advance_search (n := 3748648491) (s := 7231637760) (p := 49) (r := 2) h1568
  have h1570 := split_prime (n := 3748648491) (s := 7231637760) (p := 47) (r := 2) (by decide) h1569 (fun _ => h1562)
  have h1571 := advance_search (n := 3748648491) (s := 7231637760) (p := 45) (r := 2) h1570
  have h1572 := split_prime (n := 3748648491) (s := 7231637760) (p := 43) (r := 2) (by decide) h1571 (fun _ => h1561)
  have h1573 := power 2230011 4197120 41 3 3 (by decide +kernel)
  have h1574 := split_power (n := 2230011) (s := 4197120) (p := 41) (e := 2) (r := 3) h1572 h1573
  have h1575 := split_power (n := 2230011) (s := 4197120) (p := 41) (e := 1) (r := 3) h1560 h1574
  have h1576 := scan 4506852231 8864317440 49 2 (by decide +kernel)
  have h1577 := power 95890473 184673280 47 2 2 (by decide +kernel)
  have h1578 := split_power (n := 95890473) (s := 184673280) (p := 47) (e := 1) (r := 2) h1576 h1577
  have h1579 := power 95890473 184673280 53 1 2 (by decide +kernel)
  have h1580 := power 95890473 184673280 59 1 2 (by decide +kernel)
  have h1581 := power 95890473 184673280 61 1 2 (by decide +kernel)
  have h1582 := scan 95890473 184673280 63 3 (by decide +kernel)
  have h1583 := split_prime (n := 95890473) (s := 184673280) (p := 61) (r := 2) (by decide) h1582 (fun _ => h1581)
  have h1584 := split_prime (n := 95890473) (s := 184673280) (p := 59) (r := 2) (by decide) h1583 (fun _ => h1580)
  have h1585 := advance_search (n := 95890473) (s := 184673280) (p := 55) (r := 2) h1584
  have h1586 := split_prime (n := 95890473) (s := 184673280) (p := 53) (r := 2) (by decide) h1585 (fun _ => h1579)
  have h1587 := advance_search (n := 95890473) (s := 184673280) (p := 49) (r := 2) h1586
  have h1588 := split_prime (n := 95890473) (s := 184673280) (p := 47) (r := 2) (by decide) h1587 (fun _ => h1578)
  have h1589 := advance_search (n := 95890473) (s := 184673280) (p := 45) (r := 2) h1588
  have h1590 := power 2230011 4197120 43 2 3 (by decide +kernel)
  have h1591 := split_power (n := 2230011) (s := 4197120) (p := 43) (e := 1) (r := 3) h1589 h1590
  have h1592 := scan 104810517 201461760 49 3 (by decide +kernel)
  have h1593 := power 2230011 4197120 47 2 3 (by decide +kernel)
  have h1594 := split_power (n := 2230011) (s := 4197120) (p := 47) (e := 1) (r := 3) h1592 h1593
  have h1595 := scan 2230011 4197120 49 4 (by decide +kernel)
  have h1596 := split_prime (n := 2230011) (s := 4197120) (p := 47) (r := 3) (by decide) h1595 (fun _ => h1594)
  have h1597 := advance_search (n := 2230011) (s := 4197120) (p := 45) (r := 3) h1596
  have h1598 := split_prime (n := 2230011) (s := 4197120) (p := 43) (r := 3) (by decide) h1597 (fun _ => h1591)
  have h1599 := split_prime (n := 2230011) (s := 4197120) (p := 41) (r := 3) (by decide) h1598 (fun _ => h1575)
  have h1600 := advance_search (n := 2230011) (s := 4197120) (p := 39) (r := 3) h1599
  have h1601 := split_prime (n := 2230011) (s := 4197120) (p := 37) (r := 3) (by decide) h1600 (fun _ => h1559)
  have h1602 := advance_search (n := 2230011) (s := 4197120) (p := 33) (r := 3) h1601
  have h1603 := split_prime (n := 2230011) (s := 4197120) (p := 31) (r := 3) (by decide) h1602 (fun _ => h1558)
  have h1604 := split_prime (n := 2230011) (s := 4197120) (p := 29) (r := 3) (by decide) h1603 (fun _ => h1372)
  have h1605 := advance_search (n := 2230011) (s := 4197120) (p := 25) (r := 3) h1604
  have h1606 := power 51290253 96708640 29 1 3 (by decide +kernel)
  have h1607 := power 1589997843 3094676480 37 1 2 (by decide +kernel)
  have h1608 := power 1589997843 3094676480 41 1 2 (by decide +kernel)
  have h1609 := power 1589997843 3094676480 43 1 2 (by decide +kernel)
  have h1610 := power 1589997843 3094676480 47 1 2 (by decide +kernel)
  have h1611 := power 1589997843 3094676480 53 1 2 (by decide +kernel)
  have h1612 := power 1589997843 3094676480 59 1 2 (by decide +kernel)
  have h1613 := power 1589997843 3094676480 61 1 2 (by decide +kernel)
  have h1614 := power 1589997843 3094676480 67 1 2 (by decide +kernel)
  have h1615 := power 1589997843 3094676480 71 1 2 (by decide +kernel)
  have h1616 := power 1589997843 3094676480 73 1 2 (by decide +kernel)
  have h1617 := scan 1589997843 3094676480 75 3 (by decide +kernel)
  have h1618 := split_prime (n := 1589997843) (s := 3094676480) (p := 73) (r := 2) (by decide) h1617 (fun _ => h1616)
  have h1619 := split_prime (n := 1589997843) (s := 3094676480) (p := 71) (r := 2) (by decide) h1618 (fun _ => h1615)
  have h1620 := advance_search (n := 1589997843) (s := 3094676480) (p := 69) (r := 2) h1619
  have h1621 := split_prime (n := 1589997843) (s := 3094676480) (p := 67) (r := 2) (by decide) h1620 (fun _ => h1614)
  have h1622 := advance_search (n := 1589997843) (s := 3094676480) (p := 63) (r := 2) h1621
  have h1623 := split_prime (n := 1589997843) (s := 3094676480) (p := 61) (r := 2) (by decide) h1622 (fun _ => h1613)
  have h1624 := split_prime (n := 1589997843) (s := 3094676480) (p := 59) (r := 2) (by decide) h1623 (fun _ => h1612)
  have h1625 := advance_search (n := 1589997843) (s := 3094676480) (p := 55) (r := 2) h1624
  have h1626 := split_prime (n := 1589997843) (s := 3094676480) (p := 53) (r := 2) (by decide) h1625 (fun _ => h1611)
  have h1627 := advance_search (n := 1589997843) (s := 3094676480) (p := 49) (r := 2) h1626
  have h1628 := split_prime (n := 1589997843) (s := 3094676480) (p := 47) (r := 2) (by decide) h1627 (fun _ => h1610)
  have h1629 := advance_search (n := 1589997843) (s := 3094676480) (p := 45) (r := 2) h1628
  have h1630 := split_prime (n := 1589997843) (s := 3094676480) (p := 43) (r := 2) (by decide) h1629 (fun _ => h1609)
  have h1631 := split_prime (n := 1589997843) (s := 3094676480) (p := 41) (r := 2) (by decide) h1630 (fun _ => h1608)
  have h1632 := advance_search (n := 1589997843) (s := 3094676480) (p := 39) (r := 2) h1631
  have h1633 := split_prime (n := 1589997843) (s := 3094676480) (p := 37) (r := 2) (by decide) h1632 (fun _ => h1607)
  have h1634 := split_jump (n := 1589997843) (s := 3094676480) (p := 33) (B := 35) (r := 2) (by decide) (by decide) h1633
  have h1635 := power 51290253 96708640 31 2 3 (by decide +kernel)
  have h1636 := split_power (n := 51290253) (s := 96708640) (p := 31) (e := 1) (r := 3) h1634 h1635
  have h1637 := power 51290253 96708640 37 1 3 (by decide +kernel)
  have h1638 := power 51290253 96708640 41 1 3 (by decide +kernel)
  have h1639 := scan 51290253 96708640 43 4 (by decide +kernel)
  have h1640 := split_prime (n := 51290253) (s := 96708640) (p := 41) (r := 3) (by decide) h1639 (fun _ => h1638)
  have h1641 := advance_search (n := 51290253) (s := 96708640) (p := 39) (r := 3) h1640
  have h1642 := split_prime (n := 51290253) (s := 96708640) (p := 37) (r := 3) (by decide) h1641 (fun _ => h1637)
  have h1643 := advance_search (n := 51290253) (s := 96708640) (p := 33) (r := 3) h1642
  have h1644 := split_prime (n := 51290253) (s := 96708640) (p := 31) (r := 3) (by decide) h1643 (fun _ => h1636)
  have h1645 := split_prime (n := 51290253) (s := 96708640) (p := 29) (r := 3) (by decide) h1644 (fun _ => h1606)
  have h1646 := advance_search (n := 51290253) (s := 96708640) (p := 25) (r := 3) h1645
  have h1647 := power 1179675819 2224473600 29 1 3 (by decide +kernel)
  have h1648 := power 1179675819 2224473600 31 1 3 (by decide +kernel)
  have h1649 := power 1179675819 2224473600 37 1 3 (by decide +kernel)
  have h1650 := power 1179675819 2224473600 41 1 3 (by decide +kernel)
  have h1651 := power 1179675819 2224473600 43 1 3 (by decide +kernel)
  have h1652 := scan 1179675819 2224473600 45 4 (by decide +kernel)
  have h1653 := split_prime (n := 1179675819) (s := 2224473600) (p := 43) (r := 3) (by decide) h1652 (fun _ => h1651)
  have h1654 := split_prime (n := 1179675819) (s := 2224473600) (p := 41) (r := 3) (by decide) h1653 (fun _ => h1650)
  have h1655 := advance_search (n := 1179675819) (s := 2224473600) (p := 39) (r := 3) h1654
  have h1656 := split_prime (n := 1179675819) (s := 2224473600) (p := 37) (r := 3) (by decide) h1655 (fun _ => h1649)
  have h1657 := advance_search (n := 1179675819) (s := 2224473600) (p := 33) (r := 3) h1656
  have h1658 := split_prime (n := 1179675819) (s := 2224473600) (p := 31) (r := 3) (by decide) h1657 (fun _ => h1648)
  have h1659 := split_prime (n := 1179675819) (s := 2224473600) (p := 29) (r := 3) (by decide) h1658 (fun _ => h1647)
  have h1660 := advance_search (n := 1179675819) (s := 2224473600) (p := 25) (r := 3) h1659
  have h1661 := power 96957 174880 23 4 4 (by decide +kernel)
  have h1662 := split_power (n := 96957) (s := 174880) (p := 23) (e := 3) (r := 4) h1660 h1661
  have h1663 := split_power (n := 96957) (s := 174880) (p := 23) (e := 2) (r := 4) h1646 h1662
  have h1664 := split_power (n := 96957) (s := 174880) (p := 23) (e := 1) (r := 4) h1605 h1663
  have h1665 := power 87164343 167884800 37 1 2 (by decide +kernel)
  have h1666 := power 87164343 167884800 41 1 2 (by decide +kernel)
  have h1667 := power 3748066749 7386931200 71 1 1 (by decide +kernel)
  have h1668 := power 3748066749 7386931200 73 1 1 (by decide +kernel)
  have h1669 := power 3748066749 7386931200 79 1 1 (by decide +kernel)
  have h1670 := scan 3748066749 7386931200 81 2 (by decide +kernel)
  have h1671 := split_prime (n := 3748066749) (s := 7386931200) (p := 79) (r := 1) (by decide) h1670 (fun _ => h1669)
  have h1672 := advance_search (n := 3748066749) (s := 7386931200) (p := 75) (r := 1) h1671
  have h1673 := split_prime (n := 3748066749) (s := 7386931200) (p := 73) (r := 1) (by decide) h1672 (fun _ => h1668)
  have h1674 := split_prime (n := 3748066749) (s := 7386931200) (p := 71) (r := 1) (by decide) h1673 (fun _ => h1667)
  have h1675 := advance_search (n := 3748066749) (s := 7386931200) (p := 69) (r := 1) h1674
  have h1676 := split_jump (n := 3748066749) (s := 7386931200) (p := 45) (B := 67) (r := 1) (by decide) (by decide) h1675
  have h1677 := power 87164343 167884800 43 2 2 (by decide +kernel)
  have h1678 := split_power (n := 87164343) (s := 167884800) (p := 43) (e := 1) (r := 2) h1676 h1677
  have h1679 := scan 4096724121 8058470400 49 2 (by decide +kernel)
  have h1680 := power 87164343 167884800 47 2 2 (by decide +kernel)
  have h1681 := split_power (n := 87164343) (s := 167884800) (p := 47) (e := 1) (r := 2) h1679 h1680
  have h1682 := power 87164343 167884800 53 1 2 (by decide +kernel)
  have h1683 := power 87164343 167884800 59 1 2 (by decide +kernel)
  have h1684 := power 87164343 167884800 61 1 2 (by decide +kernel)
  have h1685 := scan 87164343 167884800 63 3 (by decide +kernel)
  have h1686 := split_prime (n := 87164343) (s := 167884800) (p := 61) (r := 2) (by decide) h1685 (fun _ => h1684)
  have h1687 := split_prime (n := 87164343) (s := 167884800) (p := 59) (r := 2) (by decide) h1686 (fun _ => h1683)
  have h1688 := advance_search (n := 87164343) (s := 167884800) (p := 55) (r := 2) h1687
  have h1689 := split_prime (n := 87164343) (s := 167884800) (p := 53) (r := 2) (by decide) h1688 (fun _ => h1682)
  have h1690 := advance_search (n := 87164343) (s := 167884800) (p := 49) (r := 2) h1689
  have h1691 := split_prime (n := 87164343) (s := 167884800) (p := 47) (r := 2) (by decide) h1690 (fun _ => h1681)
  have h1692 := advance_search (n := 87164343) (s := 167884800) (p := 45) (r := 2) h1691
  have h1693 := split_prime (n := 87164343) (s := 167884800) (p := 43) (r := 2) (by decide) h1692 (fun _ => h1678)
  have h1694 := split_prime (n := 87164343) (s := 167884800) (p := 41) (r := 2) (by decide) h1693 (fun _ => h1666)
  have h1695 := advance_search (n := 87164343) (s := 167884800) (p := 39) (r := 2) h1694
  have h1696 := split_prime (n := 87164343) (s := 167884800) (p := 37) (r := 2) (by decide) h1695 (fun _ => h1665)
  have h1697 := advance_search (n := 87164343) (s := 167884800) (p := 33) (r := 2) h1696
  have h1698 := power 2811753 5246400 31 2 3 (by decide +kernel)
  have h1699 := split_power (n := 2811753) (s := 5246400) (p := 31) (e := 1) (r := 3) h1697 h1698
  have h1700 := power 2811753 5246400 37 1 3 (by decide +kernel)
  have h1701 := scan 115281873 220348800 43 3 (by decide +kernel)
  have h1702 := power 4726556793 9039547200 43 1 2 (by decide +kernel)
  have h1703 := scan 4726556793 9039547200 45 3 (by decide +kernel)
  have h1704 := split_prime (n := 4726556793) (s := 9039547200) (p := 43) (r := 2) (by decide) h1703 (fun _ => h1702)
  have h1705 := power 2811753 5246400 41 3 3 (by decide +kernel)
  have h1706 := split_power (n := 2811753) (s := 5246400) (p := 41) (e := 2) (r := 3) h1704 h1705
  have h1707 := split_power (n := 2811753) (s := 5246400) (p := 41) (e := 1) (r := 3) h1701 h1706
  have h1708 := power 120905379 230841600 47 1 2 (by decide +kernel)
  have h1709 := scan 120905379 230841600 49 3 (by decide +kernel)
  have h1710 := split_prime (n := 120905379) (s := 230841600) (p := 47) (r := 2) (by decide) h1709 (fun _ => h1708)
  have h1711 := advance_search (n := 120905379) (s := 230841600) (p := 45) (r := 2) h1710
  have h1712 := power 2811753 5246400 43 2 3 (by decide +kernel)
  have h1713 := split_power (n := 2811753) (s := 5246400) (p := 43) (e := 1) (r := 3) h1711 h1712
  have h1714 := scan 2811753 5246400 45 4 (by decide +kernel)
  have h1715 := split_prime (n := 2811753) (s := 5246400) (p := 43) (r := 3) (by decide) h1714 (fun _ => h1713)
  have h1716 := split_prime (n := 2811753) (s := 5246400) (p := 41) (r := 3) (by decide) h1715 (fun _ => h1707)
  have h1717 := advance_search (n := 2811753) (s := 5246400) (p := 39) (r := 3) h1716
  have h1718 := split_prime (n := 2811753) (s := 5246400) (p := 37) (r := 3) (by decide) h1717 (fun _ => h1700)
  have h1719 := advance_search (n := 2811753) (s := 5246400) (p := 33) (r := 3) h1718
  have h1720 := split_prime (n := 2811753) (s := 5246400) (p := 31) (r := 3) (by decide) h1719 (fun _ => h1699)
  have h1721 := power 2527765947 4874255360 37 1 2 (by decide +kernel)
  have h1722 := power 2527765947 4874255360 41 1 2 (by decide +kernel)
  have h1723 := power 2527765947 4874255360 43 1 2 (by decide +kernel)
  have h1724 := power 2527765947 4874255360 47 1 2 (by decide +kernel)
  have h1725 := scan 2527765947 4874255360 49 3 (by decide +kernel)
  have h1726 := split_prime (n := 2527765947) (s := 4874255360) (p := 47) (r := 2) (by decide) h1725 (fun _ => h1724)
  have h1727 := advance_search (n := 2527765947) (s := 4874255360) (p := 45) (r := 2) h1726
  have h1728 := split_prime (n := 2527765947) (s := 4874255360) (p := 43) (r := 2) (by decide) h1727 (fun _ => h1723)
  have h1729 := split_prime (n := 2527765947) (s := 4874255360) (p := 41) (r := 2) (by decide) h1728 (fun _ => h1722)
  have h1730 := advance_search (n := 2527765947) (s := 4874255360) (p := 39) (r := 2) h1729
  have h1731 := split_prime (n := 2527765947) (s := 4874255360) (p := 37) (r := 2) (by decide) h1730 (fun _ => h1721)
  have h1732 := advance_search (n := 2527765947) (s := 4874255360) (p := 33) (r := 2) h1731
  have h1733 := power 81540837 152320480 31 2 3 (by decide +kernel)
  have h1734 := split_power (n := 81540837) (s := 152320480) (p := 31) (e := 1) (r := 3) h1732 h1733
  have h1735 := power 81540837 152320480 37 1 3 (by decide +kernel)
  have h1736 := power 81540837 152320480 41 1 3 (by decide +kernel)
  have h1737 := power 81540837 152320480 43 1 3 (by decide +kernel)
  have h1738 := scan 81540837 152320480 45 4 (by decide +kernel)
  have h1739 := split_prime (n := 81540837) (s := 152320480) (p := 43) (r := 3) (by decide) h1738 (fun _ => h1737)
  have h1740 := split_prime (n := 81540837) (s := 152320480) (p := 41) (r := 3) (by decide) h1739 (fun _ => h1736)
  have h1741 := advance_search (n := 81540837) (s := 152320480) (p := 39) (r := 3) h1740
  have h1742 := split_prime (n := 81540837) (s := 152320480) (p := 37) (r := 3) (by decide) h1741 (fun _ => h1735)
  have h1743 := advance_search (n := 81540837) (s := 152320480) (p := 33) (r := 3) h1742
  have h1744 := split_prime (n := 81540837) (s := 152320480) (p := 31) (r := 3) (by decide) h1743 (fun _ => h1734)
  have h1745 := power 96957 174880 29 3 4 (by decide +kernel)
  have h1746 := split_power (n := 96957) (s := 174880) (p := 29) (e := 2) (r := 4) h1744 h1745
  have h1747 := split_power (n := 96957) (s := 174880) (p := 29) (e := 1) (r := 4) h1720 h1746
  have h1748 := power 3005667 5596160 37 1 3 (by decide +kernel)
  have h1749 := power 3005667 5596160 41 1 3 (by decide +kernel)
  have h1750 := scan 129243681 246231040 45 3 (by decide +kernel)
  have h1751 := power 3005667 5596160 43 2 3 (by decide +kernel)
  have h1752 := split_power (n := 3005667) (s := 5596160) (p := 43) (e := 1) (r := 3) h1750 h1751
  have h1753 := scan 3005667 5596160 45 4 (by decide +kernel)
  have h1754 := split_prime (n := 3005667) (s := 5596160) (p := 43) (r := 3) (by decide) h1753 (fun _ => h1752)
  have h1755 := split_prime (n := 3005667) (s := 5596160) (p := 41) (r := 3) (by decide) h1754 (fun _ => h1749)
  have h1756 := advance_search (n := 3005667) (s := 5596160) (p := 39) (r := 3) h1755
  have h1757 := split_prime (n := 3005667) (s := 5596160) (p := 37) (r := 3) (by decide) h1756 (fun _ => h1748)
  have h1758 := advance_search (n := 3005667) (s := 5596160) (p := 33) (r := 3) h1757
  have h1759 := scan 93175677 173655840 33 4 (by decide +kernel)
  have h1760 := power 96957 174880 31 3 4 (by decide +kernel)
  have h1761 := split_power (n := 96957) (s := 174880) (p := 31) (e := 2) (r := 4) h1759 h1760
  have h1762 := split_power (n := 96957) (s := 174880) (p := 31) (e := 1) (r := 4) h1758 h1761
  have h1763 := scan 96957 174880 33 5 (by decide +kernel)
  have h1764 := split_prime (n := 96957) (s := 174880) (p := 31) (r := 4) (by decide) h1763 (fun _ => h1762)
  have h1765 := split_prime (n := 96957) (s := 174880) (p := 29) (r := 4) (by decide) h1764 (fun _ => h1747)
  have h1766 := advance_search (n := 96957) (s := 174880) (p := 25) (r := 4) h1765
  have h1767 := split_prime (n := 96957) (s := 174880) (p := 23) (r := 4) (by decide) h1766 (fun _ => h1664)
  have h1768 := advance_search (n := 96957) (s := 174880) (p := 21) (r := 4) h1767
  have h1769 := power 42370209 79955136 29 1 3 (by decide +kernel)
  have h1770 := power 1313476479 2558564352 41 1 2 (by decide +kernel)
  have h1771 := power 1313476479 2558564352 43 1 2 (by decide +kernel)
  have h1772 := power 1313476479 2558564352 47 1 2 (by decide +kernel)
  have h1773 := power 1313476479 2558564352 53 1 2 (by decide +kernel)
  have h1774 := power 1313476479 2558564352 59 1 2 (by decide +kernel)
  have h1775 := power 1313476479 2558564352 61 1 2 (by decide +kernel)
  have h1776 := power 1313476479 2558564352 67 1 2 (by decide +kernel)
  have h1777 := scan 1313476479 2558564352 69 3 (by decide +kernel)
  have h1778 := split_prime (n := 1313476479) (s := 2558564352) (p := 67) (r := 2) (by decide) h1777 (fun _ => h1776)
  have h1779 := advance_search (n := 1313476479) (s := 2558564352) (p := 63) (r := 2) h1778
  have h1780 := split_prime (n := 1313476479) (s := 2558564352) (p := 61) (r := 2) (by decide) h1779 (fun _ => h1775)
  have h1781 := split_prime (n := 1313476479) (s := 2558564352) (p := 59) (r := 2) (by decide) h1780 (fun _ => h1774)
  have h1782 := advance_search (n := 1313476479) (s := 2558564352) (p := 55) (r := 2) h1781
  have h1783 := split_prime (n := 1313476479) (s := 2558564352) (p := 53) (r := 2) (by decide) h1782 (fun _ => h1773)
  have h1784 := advance_search (n := 1313476479) (s := 2558564352) (p := 49) (r := 2) h1783
  have h1785 := split_prime (n := 1313476479) (s := 2558564352) (p := 47) (r := 2) (by decide) h1784 (fun _ => h1772)
  have h1786 := advance_search (n := 1313476479) (s := 2558564352) (p := 45) (r := 2) h1785
  have h1787 := split_prime (n := 1313476479) (s := 2558564352) (p := 43) (r := 2) (by decide) h1786 (fun _ => h1771)
  have h1788 := split_prime (n := 1313476479) (s := 2558564352) (p := 41) (r := 2) (by decide) h1787 (fun _ => h1770)
  have h1789 := advance_search (n := 1313476479) (s := 2558564352) (p := 39) (r := 2) h1788
  have h1790 := split_jump (n := 1313476479) (s := 2558564352) (p := 33) (B := 37) (r := 2) (by decide) (by decide) h1789
  have h1791 := power 42370209 79955136 31 2 3 (by decide +kernel)
  have h1792 := split_power (n := 42370209) (s := 79955136) (p := 31) (e := 1) (r := 3) h1790 h1791
  have h1793 := power 42370209 79955136 37 1 3 (by decide +kernel)
  have h1794 := power 42370209 79955136 41 1 3 (by decide +kernel)
  have h1795 := power 42370209 79955136 43 1 3 (by decide +kernel)
  have h1796 := scan 42370209 79955136 45 4 (by decide +kernel)
  have h1797 := split_prime (n := 42370209) (s := 79955136) (p := 43) (r := 3) (by decide) h1796 (fun _ => h1795)
  have h1798 := split_prime (n := 42370209) (s := 79955136) (p := 41) (r := 3) (by decide) h1797 (fun _ => h1794)
  have h1799 := advance_search (n := 42370209) (s := 79955136) (p := 39) (r := 3) h1798
  have h1800 := split_prime (n := 42370209) (s := 79955136) (p := 37) (r := 3) (by decide) h1799 (fun _ => h1793)
  have h1801 := advance_search (n := 42370209) (s := 79955136) (p := 33) (r := 3) h1800
  have h1802 := split_prime (n := 42370209) (s := 79955136) (p := 31) (r := 3) (by decide) h1801 (fun _ => h1792)
  have h1803 := split_prime (n := 42370209) (s := 79955136) (p := 29) (r := 3) (by decide) h1802 (fun _ => h1769)
  have h1804 := advance_search (n := 42370209) (s := 79955136) (p := 25) (r := 3) h1803
  have h1805 := power 1842183 3331464 23 2 4 (by decide +kernel)
  have h1806 := split_power (n := 1842183) (s := 3331464) (p := 23) (e := 1) (r := 4) h1804 h1805
  have h1807 := power 53423307 99943920 31 1 3 (by decide +kernel)
  have h1808 := scan 53423307 99943920 33 4 (by decide +kernel)
  have h1809 := split_prime (n := 53423307) (s := 99943920) (p := 31) (r := 3) (by decide) h1808 (fun _ => h1807)
  have h1810 := power 1842183 3331464 29 2 4 (by decide +kernel)
  have h1811 := split_power (n := 1842183) (s := 3331464) (p := 29) (e := 1) (r := 4) h1809 h1810
  have h1812 := power 57107673 106606848 37 1 3 (by decide +kernel)
  have h1813 := power 57107673 106606848 41 1 3 (by decide +kernel)
  have h1814 := scan 57107673 106606848 43 4 (by decide +kernel)
  have h1815 := split_prime (n := 57107673) (s := 106606848) (p := 41) (r := 3) (by decide) h1814 (fun _ => h1813)
  have h1816 := advance_search (n := 57107673) (s := 106606848) (p := 39) (r := 3) h1815
  have h1817 := split_prime (n := 57107673) (s := 106606848) (p := 37) (r := 3) (by decide) h1816 (fun _ => h1812)
  have h1818 := advance_search (n := 57107673) (s := 106606848) (p := 33) (r := 3) h1817
  have h1819 := power 1842183 3331464 31 2 4 (by decide +kernel)
  have h1820 := split_power (n := 1842183) (s := 3331464) (p := 31) (e := 1) (r := 4) h1818 h1819
  have h1821 := scan 1842183 3331464 33 5 (by decide +kernel)
  have h1822 := split_prime (n := 1842183) (s := 3331464) (p := 31) (r := 4) (by decide) h1821 (fun _ => h1820)
  have h1823 := split_prime (n := 1842183) (s := 3331464) (p := 29) (r := 4) (by decide) h1822 (fun _ => h1811)
  have h1824 := advance_search (n := 1842183) (s := 3331464) (p := 25) (r := 4) h1823
  have h1825 := split_prime (n := 1842183) (s := 3331464) (p := 23) (r := 4) (by decide) h1824 (fun _ => h1806)
  have h1826 := advance_search (n := 1842183) (s := 3331464) (p := 21) (r := 4) h1825
  have h1827 := power 805033971 1519357440 29 1 3 (by decide +kernel)
  have h1828 := power 805033971 1519357440 31 1 3 (by decide +kernel)
  have h1829 := power 805033971 1519357440 37 1 3 (by decide +kernel)
  have h1830 := power 805033971 1519357440 41 1 3 (by decide +kernel)
  have h1831 := power 805033971 1519357440 43 1 3 (by decide +kernel)
  have h1832 := scan 805033971 1519357440 45 4 (by decide +kernel)
  have h1833 := split_prime (n := 805033971) (s := 1519357440) (p := 43) (r := 3) (by decide) h1832 (fun _ => h1831)
  have h1834 := split_prime (n := 805033971) (s := 1519357440) (p := 41) (r := 3) (by decide) h1833 (fun _ => h1830)
  have h1835 := advance_search (n := 805033971) (s := 1519357440) (p := 39) (r := 3) h1834
  have h1836 := split_prime (n := 805033971) (s := 1519357440) (p := 37) (r := 3) (by decide) h1835 (fun _ => h1829)
  have h1837 := advance_search (n := 805033971) (s := 1519357440) (p := 33) (r := 3) h1836
  have h1838 := split_prime (n := 805033971) (s := 1519357440) (p := 31) (r := 3) (by decide) h1837 (fun _ => h1828)
  have h1839 := split_prime (n := 805033971) (s := 1519357440) (p := 29) (r := 3) (by decide) h1838 (fun _ => h1827)
  have h1840 := advance_search (n := 805033971) (s := 1519357440) (p := 25) (r := 3) h1839
  have h1841 := power 35001477 63306560 23 2 4 (by decide +kernel)
  have h1842 := split_power (n := 35001477) (s := 63306560) (p := 23) (e := 1) (r := 4) h1840 h1841
  have h1843 := power 1015042833 1899196800 31 1 3 (by decide +kernel)
  have h1844 := scan 1015042833 1899196800 33 4 (by decide +kernel)
  have h1845 := split_prime (n := 1015042833) (s := 1899196800) (p := 31) (r := 3) (by decide) h1844 (fun _ => h1843)
  have h1846 := power 35001477 63306560 29 2 4 (by decide +kernel)
  have h1847 := split_power (n := 35001477) (s := 63306560) (p := 29) (e := 1) (r := 4) h1845 h1846
  have h1848 := scan 35001477 63306560 31 5 (by decide +kernel)
  have h1849 := split_prime (n := 35001477) (s := 63306560) (p := 29) (r := 4) (by decide) h1848 (fun _ => h1847)
  have h1850 := advance_search (n := 35001477) (s := 63306560) (p := 25) (r := 4) h1849
  have h1851 := split_prime (n := 35001477) (s := 63306560) (p := 23) (r := 4) (by decide) h1850 (fun _ => h1842)
  have h1852 := advance_search (n := 35001477) (s := 63306560) (p := 21) (r := 4) h1851
  have h1853 := power 5103 8744 19 4 5 (by decide +kernel)
  have h1854 := split_power (n := 5103) (s := 8744) (p := 19) (e := 3) (r := 5) h1852 h1853
  have h1855 := split_power (n := 5103) (s := 8744) (p := 19) (e := 2) (r := 5) h1826 h1854
  have h1856 := split_power (n := 5103) (s := 8744) (p := 19) (e := 1) (r := 5) h1768 h1855
  have h1857 := power 105514731 201461760 37 1 2 (by decide +kernel)
  have h1858 := scan 105514731 201461760 39 3 (by decide +kernel)
  have h1859 := split_prime (n := 105514731) (s := 201461760) (p := 37) (r := 2) (by decide) h1858 (fun _ => h1857)
  have h1860 := advance_search (n := 105514731) (s := 201461760) (p := 33) (r := 2) h1859
  have h1861 := power 3403701 6295680 31 2 3 (by decide +kernel)
  have h1862 := split_power (n := 3403701) (s := 6295680) (p := 31) (e := 1) (r := 3) h1860 h1861
  have h1863 := scan 3403701 6295680 37 4 (by decide +kernel)
  have h1864 := advance_search (n := 3403701) (s := 6295680) (p := 33) (r := 3) h1863
  have h1865 := split_prime (n := 3403701) (s := 6295680) (p := 31) (r := 3) (by decide) h1864 (fun _ => h1862)
  have h1866 := power 3059927199 5849106432 37 1 2 (by decide +kernel)
  have h1867 := scan 3059927199 5849106432 39 3 (by decide +kernel)
  have h1868 := split_prime (n := 3059927199) (s := 5849106432) (p := 37) (r := 2) (by decide) h1867 (fun _ => h1866)
  have h1869 := advance_search (n := 3059927199) (s := 5849106432) (p := 33) (r := 2) h1868
  have h1870 := power 98707329 182784576 31 2 3 (by decide +kernel)
  have h1871 := split_power (n := 98707329) (s := 182784576) (p := 31) (e := 1) (r := 3) h1869 h1870
  have h1872 := power 98707329 182784576 37 1 3 (by decide +kernel)
  have h1873 := scan 98707329 182784576 39 4 (by decide +kernel)
  have h1874 := split_prime (n := 98707329) (s := 182784576) (p := 37) (r := 3) (by decide) h1873 (fun _ => h1872)
  have h1875 := advance_search (n := 98707329) (s := 182784576) (p := 33) (r := 3) h1874
  have h1876 := split_prime (n := 98707329) (s := 182784576) (p := 31) (r := 3) (by decide) h1875 (fun _ => h1871)
  have h1877 := power 117369 209856 29 3 4 (by decide +kernel)
  have h1878 := split_power (n := 117369) (s := 209856) (p := 29) (e := 2) (r := 4) h1876 h1877
  have h1879 := split_power (n := 117369) (s := 209856) (p := 29) (e := 1) (r := 4) h1865 h1878
  have h1880 := power 3638439 6715392 37 1 3 (by decide +kernel)
  have h1881 := scan 3638439 6715392 39 4 (by decide +kernel)
  have h1882 := split_prime (n := 3638439) (s := 6715392) (p := 37) (r := 3) (by decide) h1881 (fun _ => h1880)
  have h1883 := advance_search (n := 3638439) (s := 6715392) (p := 33) (r := 3) h1882
  have h1884 := power 117369 209856 31 2 4 (by decide +kernel)
  have h1885 := split_power (n := 117369) (s := 209856) (p := 31) (e := 1) (r := 4) h1883 h1884
  have h1886 := scan 117369 209856 33 5 (by decide +kernel)
  have h1887 := split_prime (n := 117369) (s := 209856) (p := 31) (r := 4) (by decide) h1886 (fun _ => h1885)
  have h1888 := split_prime (n := 117369) (s := 209856) (p := 29) (r := 4) (by decide) h1887 (fun _ => h1879)
  have h1889 := advance_search (n := 117369) (s := 209856) (p := 25) (r := 4) h1888
  have h1890 := scan 2699487 4835432 25 5 (by decide +kernel)
  have h1891 := power 5103 8744 23 3 5 (by decide +kernel)
  have h1892 := split_power (n := 5103) (s := 8744) (p := 23) (e := 2) (r := 5) h1890 h1891
  have h1893 := split_power (n := 5103) (s := 8744) (p := 23) (e := 1) (r := 5) h1889 h1892
  have h1894 := scan 147987 262320 31 5 (by decide +kernel)
  have h1895 := power 5103 8744 29 2 5 (by decide +kernel)
  have h1896 := split_power (n := 5103) (s := 8744) (p := 29) (e := 1) (r := 5) h1894 h1895
  have h1897 := scan 5103 8744 31 6 (by decide +kernel)
  have h1898 := split_prime (n := 5103) (s := 8744) (p := 29) (r := 5) (by decide) h1897 (fun _ => h1896)
  have h1899 := advance_search (n := 5103) (s := 8744) (p := 25) (r := 5) h1898
  have h1900 := split_prime (n := 5103) (s := 8744) (p := 23) (r := 5) (by decide) h1899 (fun _ => h1893)
  have h1901 := advance_search (n := 5103) (s := 8744) (p := 21) (r := 5) h1900
  have h1902 := split_prime (n := 5103) (s := 8744) (p := 19) (r := 5) (by decide) h1901 (fun _ => h1856)
  have h1903 := split_prime (n := 5103) (s := 8744) (p := 17) (r := 5) (by decide) h1902 (fun _ => h1175)
  have h1904 := advance_search (n := 5103) (s := 8744) (p := 15) (r := 5) h1903
  have h1905 := split_prime (n := 5103) (s := 8744) (p := 13) (r := 5) (by decide) h1904 (fun _ => h890)
  have h1906 := split_prime (n := 5103) (s := 8744) (p := 11) (r := 5) (by decide) h1905 (fun _ => h449)
  have h1907 := advance_search (n := 5103) (s := 8744) (p := 9) (r := 5) h1906
  have h1908 := power 35721 62301 11 1 5 (by decide +kernel)
  have h1909 := power 35721 62301 13 1 5 (by decide +kernel)
  have h1910 := scan 607257 1121418 19 5 (by decide +kernel)
  have h1911 := power 10323369 19126407 19 1 4 (by decide +kernel)
  have h1912 := power 10323369 19126407 23 1 4 (by decide +kernel)
  have h1913 := power 10323369 19126407 29 1 4 (by decide +kernel)
  have h1914 := power 10323369 19126407 31 1 4 (by decide +kernel)
  have h1915 := scan 10323369 19126407 33 5 (by decide +kernel)
  have h1916 := split_prime (n := 10323369) (s := 19126407) (p := 31) (r := 4) (by decide) h1915 (fun _ => h1914)
  have h1917 := split_prime (n := 10323369) (s := 19126407) (p := 29) (r := 4) (by decide) h1916 (fun _ => h1913)
  have h1918 := advance_search (n := 10323369) (s := 19126407) (p := 25) (r := 4) h1917
  have h1919 := split_prime (n := 10323369) (s := 19126407) (p := 23) (r := 4) (by decide) h1918 (fun _ => h1912)
  have h1920 := advance_search (n := 10323369) (s := 19126407) (p := 21) (r := 4) h1919
  have h1921 := split_prime (n := 10323369) (s := 19126407) (p := 19) (r := 4) (by decide) h1920 (fun _ => h1911)
  have h1922 := power 35721 62301 17 3 5 (by decide +kernel)
  have h1923 := split_power (n := 35721) (s := 62301) (p := 17) (e := 2) (r := 5) h1921 h1922
  have h1924 := split_power (n := 35721) (s := 62301) (p := 17) (e := 1) (r := 5) h1910 h1923
  have h1925 := power 35721 62301 19 1 5 (by decide +kernel)
  have h1926 := power 821583 1495224 29 1 4 (by decide +kernel)
  have h1927 := power 25469073 47847168 37 1 3 (by decide +kernel)
  have h1928 := scan 25469073 47847168 39 4 (by decide +kernel)
  have h1929 := split_prime (n := 25469073) (s := 47847168) (p := 37) (r := 3) (by decide) h1928 (fun _ => h1927)
  have h1930 := advance_search (n := 25469073) (s := 47847168) (p := 33) (r := 3) h1929
  have h1931 := power 821583 1495224 31 2 4 (by decide +kernel)
  have h1932 := split_power (n := 821583) (s := 1495224) (p := 31) (e := 1) (r := 4) h1930 h1931
  have h1933 := scan 821583 1495224 33 5 (by decide +kernel)
  have h1934 := split_prime (n := 821583) (s := 1495224) (p := 31) (r := 4) (by decide) h1933 (fun _ => h1932)
  have h1935 := split_prime (n := 821583) (s := 1495224) (p := 29) (r := 4) (by decide) h1934 (fun _ => h1926)
  have h1936 := advance_search (n := 821583) (s := 1495224) (p := 25) (r := 4) h1935
  have h1937 := power 35721 62301 23 2 5 (by decide +kernel)
  have h1938 := split_power (n := 35721) (s := 62301) (p := 23) (e := 1) (r := 5) h1936 h1937
  have h1939 := power 32113179 59808960 37 1 3 (by decide +kernel)
  have h1940 := scan 32113179 59808960 39 4 (by decide +kernel)
  have h1941 := split_prime (n := 32113179) (s := 59808960) (p := 37) (r := 3) (by decide) h1940 (fun _ => h1939)
  have h1942 := advance_search (n := 32113179) (s := 59808960) (p := 33) (r := 3) h1941
  have h1943 := power 1035909 1869030 31 2 4 (by decide +kernel)
  have h1944 := split_power (n := 1035909) (s := 1869030) (p := 31) (e := 1) (r := 4) h1942 h1943
  have h1945 := scan 1035909 1869030 33 5 (by decide +kernel)
  have h1946 := split_prime (n := 1035909) (s := 1869030) (p := 31) (r := 4) (by decide) h1945 (fun _ => h1944)
  have h1947 := power 35721 62301 29 2 5 (by decide +kernel)
  have h1948 := split_power (n := 35721) (s := 62301) (p := 29) (e := 1) (r := 5) h1946 h1947
  have h1949 := scan 35721 62301 31 6 (by decide +kernel)
  have h1950 := split_prime (n := 35721) (s := 62301) (p := 29) (r := 5) (by decide) h1949 (fun _ => h1948)
  have h1951 := advance_search (n := 35721) (s := 62301) (p := 25) (r := 5) h1950
  have h1952 := split_prime (n := 35721) (s := 62301) (p := 23) (r := 5) (by decide) h1951 (fun _ => h1938)
  have h1953 := advance_search (n := 35721) (s := 62301) (p := 21) (r := 5) h1952
  have h1954 := split_prime (n := 35721) (s := 62301) (p := 19) (r := 5) (by decide) h1953 (fun _ => h1925)
  have h1955 := split_prime (n := 35721) (s := 62301) (p := 17) (r := 5) (by decide) h1954 (fun _ => h1924)
  have h1956 := advance_search (n := 35721) (s := 62301) (p := 15) (r := 5) h1955
  have h1957 := split_prime (n := 35721) (s := 62301) (p := 13) (r := 5) (by decide) h1956 (fun _ => h1909)
  have h1958 := split_prime (n := 35721) (s := 62301) (p := 11) (r := 5) (by decide) h1957 (fun _ => h1908)
  have h1959 := advance_search (n := 35721) (s := 62301) (p := 9) (r := 5) h1958
  have h1960 := power 250047 437200 11 1 5 (by decide +kernel)
  have h1961 := power 250047 437200 13 1 5 (by decide +kernel)
  have h1962 := power 250047 437200 17 1 5 (by decide +kernel)
  have h1963 := power 109270539 209856000 29 1 3 (by decide +kernel)
  have h1964 := power 109270539 209856000 31 1 3 (by decide +kernel)
  have h1965 := power 109270539 209856000 37 1 3 (by decide +kernel)
  have h1966 := power 109270539 209856000 41 1 3 (by decide +kernel)
  have h1967 := power 109270539 209856000 43 1 3 (by decide +kernel)
  have h1968 := power 109270539 209856000 47 1 3 (by decide +kernel)
  have h1969 := power 109270539 209856000 53 1 3 (by decide +kernel)
  have h1970 := power 109270539 209856000 59 1 3 (by decide +kernel)
  have h1971 := power 109270539 209856000 61 1 3 (by decide +kernel)
  have h1972 := power 109270539 209856000 67 1 3 (by decide +kernel)
  have h1973 := power 109270539 209856000 71 1 3 (by decide +kernel)
  have h1974 := power 109270539 209856000 73 1 3 (by decide +kernel)
  have h1975 := scan 109270539 209856000 75 4 (by decide +kernel)
  have h1976 := split_prime (n := 109270539) (s := 209856000) (p := 73) (r := 3) (by decide) h1975 (fun _ => h1974)
  have h1977 := split_prime (n := 109270539) (s := 209856000) (p := 71) (r := 3) (by decide) h1976 (fun _ => h1973)
  have h1978 := advance_search (n := 109270539) (s := 209856000) (p := 69) (r := 3) h1977
  have h1979 := split_prime (n := 109270539) (s := 209856000) (p := 67) (r := 3) (by decide) h1978 (fun _ => h1972)
  have h1980 := advance_search (n := 109270539) (s := 209856000) (p := 63) (r := 3) h1979
  have h1981 := split_prime (n := 109270539) (s := 209856000) (p := 61) (r := 3) (by decide) h1980 (fun _ => h1971)
  have h1982 := split_prime (n := 109270539) (s := 209856000) (p := 59) (r := 3) (by decide) h1981 (fun _ => h1970)
  have h1983 := advance_search (n := 109270539) (s := 209856000) (p := 55) (r := 3) h1982
  have h1984 := split_prime (n := 109270539) (s := 209856000) (p := 53) (r := 3) (by decide) h1983 (fun _ => h1969)
  have h1985 := advance_search (n := 109270539) (s := 209856000) (p := 49) (r := 3) h1984
  have h1986 := split_prime (n := 109270539) (s := 209856000) (p := 47) (r := 3) (by decide) h1985 (fun _ => h1968)
  have h1987 := advance_search (n := 109270539) (s := 209856000) (p := 45) (r := 3) h1986
  have h1988 := split_prime (n := 109270539) (s := 209856000) (p := 43) (r := 3) (by decide) h1987 (fun _ => h1967)
  have h1989 := split_prime (n := 109270539) (s := 209856000) (p := 41) (r := 3) (by decide) h1988 (fun _ => h1966)
  have h1990 := advance_search (n := 109270539) (s := 209856000) (p := 39) (r := 3) h1989
  have h1991 := split_prime (n := 109270539) (s := 209856000) (p := 37) (r := 3) (by decide) h1990 (fun _ => h1965)
  have h1992 := advance_search (n := 109270539) (s := 209856000) (p := 33) (r := 3) h1991
  have h1993 := split_prime (n := 109270539) (s := 209856000) (p := 31) (r := 3) (by decide) h1992 (fun _ => h1964)
  have h1994 := split_prime (n := 109270539) (s := 209856000) (p := 29) (r := 3) (by decide) h1993 (fun _ => h1963)
  have h1995 := advance_search (n := 109270539) (s := 209856000) (p := 25) (r := 3) h1994
  have h1996 := power 4750893 8744000 23 2 4 (by decide +kernel)
  have h1997 := split_power (n := 4750893) (s := 8744000) (p := 23) (e := 1) (r := 4) h1995 h1996
  have h1998 := power 137775897 262320000 31 1 3 (by decide +kernel)
  have h1999 := power 137775897 262320000 37 1 3 (by decide +kernel)
  have h2000 := power 137775897 262320000 41 1 3 (by decide +kernel)
  have h2001 := power 5924363571 11542080000 47 1 2 (by decide +kernel)
  have h2002 := power 5924363571 11542080000 53 1 2 (by decide +kernel)
  have h2003 := power 5924363571 11542080000 59 1 2 (by decide +kernel)
  have h2004 := power 5924363571 11542080000 61 1 2 (by decide +kernel)
  have h2005 := power 5924363571 11542080000 67 1 2 (by decide +kernel)
  have h2006 := power 5924363571 11542080000 71 1 2 (by decide +kernel)
  have h2007 := power 5924363571 11542080000 73 1 2 (by decide +kernel)
  have h2008 := scan 5924363571 11542080000 75 3 (by decide +kernel)
  have h2009 := split_prime (n := 5924363571) (s := 11542080000) (p := 73) (r := 2) (by decide) h2008 (fun _ => h2007)
  have h2010 := split_prime (n := 5924363571) (s := 11542080000) (p := 71) (r := 2) (by decide) h2009 (fun _ => h2006)
  have h2011 := advance_search (n := 5924363571) (s := 11542080000) (p := 69) (r := 2) h2010
  have h2012 := split_prime (n := 5924363571) (s := 11542080000) (p := 67) (r := 2) (by decide) h2011 (fun _ => h2005)
  have h2013 := advance_search (n := 5924363571) (s := 11542080000) (p := 63) (r := 2) h2012
  have h2014 := split_prime (n := 5924363571) (s := 11542080000) (p := 61) (r := 2) (by decide) h2013 (fun _ => h2004)
  have h2015 := split_prime (n := 5924363571) (s := 11542080000) (p := 59) (r := 2) (by decide) h2014 (fun _ => h2003)
  have h2016 := advance_search (n := 5924363571) (s := 11542080000) (p := 55) (r := 2) h2015
  have h2017 := split_prime (n := 5924363571) (s := 11542080000) (p := 53) (r := 2) (by decide) h2016 (fun _ => h2002)
  have h2018 := advance_search (n := 5924363571) (s := 11542080000) (p := 49) (r := 2) h2017
  have h2019 := split_prime (n := 5924363571) (s := 11542080000) (p := 47) (r := 2) (by decide) h2018 (fun _ => h2001)
  have h2020 := advance_search (n := 5924363571) (s := 11542080000) (p := 45) (r := 2) h2019
  have h2021 := power 137775897 262320000 43 2 3 (by decide +kernel)
  have h2022 := split_power (n := 137775897) (s := 262320000) (p := 43) (e := 1) (r := 3) h2020 h2021
  have h2023 := power 137775897 262320000 47 1 3 (by decide +kernel)
  have h2024 := power 137775897 262320000 53 1 3 (by decide +kernel)
  have h2025 := power 137775897 262320000 59 1 3 (by decide +kernel)
  have h2026 := power 137775897 262320000 61 1 3 (by decide +kernel)
  have h2027 := scan 137775897 262320000 63 4 (by decide +kernel)
  have h2028 := split_prime (n := 137775897) (s := 262320000) (p := 61) (r := 3) (by decide) h2027 (fun _ => h2026)
  have h2029 := split_prime (n := 137775897) (s := 262320000) (p := 59) (r := 3) (by decide) h2028 (fun _ => h2025)
  have h2030 := advance_search (n := 137775897) (s := 262320000) (p := 55) (r := 3) h2029
  have h2031 := split_prime (n := 137775897) (s := 262320000) (p := 53) (r := 3) (by decide) h2030 (fun _ => h2024)
  have h2032 := advance_search (n := 137775897) (s := 262320000) (p := 49) (r := 3) h2031
  have h2033 := split_prime (n := 137775897) (s := 262320000) (p := 47) (r := 3) (by decide) h2032 (fun _ => h2023)
  have h2034 := advance_search (n := 137775897) (s := 262320000) (p := 45) (r := 3) h2033
  have h2035 := split_prime (n := 137775897) (s := 262320000) (p := 43) (r := 3) (by decide) h2034 (fun _ => h2022)
  have h2036 := split_prime (n := 137775897) (s := 262320000) (p := 41) (r := 3) (by decide) h2035 (fun _ => h2000)
  have h2037 := advance_search (n := 137775897) (s := 262320000) (p := 39) (r := 3) h2036
  have h2038 := split_prime (n := 137775897) (s := 262320000) (p := 37) (r := 3) (by decide) h2037 (fun _ => h1999)
  have h2039 := advance_search (n := 137775897) (s := 262320000) (p := 33) (r := 3) h2038
  have h2040 := split_prime (n := 137775897) (s := 262320000) (p := 31) (r := 3) (by decide) h2039 (fun _ => h1998)
  have h2041 := power 4750893 8744000 29 2 4 (by decide +kernel)
  have h2042 := split_power (n := 4750893) (s := 8744000) (p := 29) (e := 1) (r := 4) h2040 h2041
  have h2043 := power 147277683 279808000 37 1 3 (by decide +kernel)
  have h2044 := power 147277683 279808000 41 1 3 (by decide +kernel)
  have h2045 := power 6332940369 12311552000 47 1 2 (by decide +kernel)
  have h2046 := power 6332940369 12311552000 53 1 2 (by decide +kernel)
  have h2047 := power 6332940369 12311552000 59 1 2 (by decide +kernel)
  have h2048 := power 6332940369 12311552000 61 1 2 (by decide +kernel)
  have h2049 := power 6332940369 12311552000 67 1 2 (by decide +kernel)
  have h2050 := power 6332940369 12311552000 71 1 2 (by decide +kernel)
  have h2051 := power 6332940369 12311552000 73 1 2 (by decide +kernel)
  have h2052 := power 6332940369 12311552000 79 1 2 (by decide +kernel)
  have h2053 := scan 6332940369 12311552000 81 3 (by decide +kernel)
  have h2054 := split_prime (n := 6332940369) (s := 12311552000) (p := 79) (r := 2) (by decide) h2053 (fun _ => h2052)
  have h2055 := advance_search (n := 6332940369) (s := 12311552000) (p := 75) (r := 2) h2054
  have h2056 := split_prime (n := 6332940369) (s := 12311552000) (p := 73) (r := 2) (by decide) h2055 (fun _ => h2051)
  have h2057 := split_prime (n := 6332940369) (s := 12311552000) (p := 71) (r := 2) (by decide) h2056 (fun _ => h2050)
  have h2058 := advance_search (n := 6332940369) (s := 12311552000) (p := 69) (r := 2) h2057
  have h2059 := split_prime (n := 6332940369) (s := 12311552000) (p := 67) (r := 2) (by decide) h2058 (fun _ => h2049)
  have h2060 := advance_search (n := 6332940369) (s := 12311552000) (p := 63) (r := 2) h2059
  have h2061 := split_prime (n := 6332940369) (s := 12311552000) (p := 61) (r := 2) (by decide) h2060 (fun _ => h2048)
  have h2062 := split_prime (n := 6332940369) (s := 12311552000) (p := 59) (r := 2) (by decide) h2061 (fun _ => h2047)
  have h2063 := advance_search (n := 6332940369) (s := 12311552000) (p := 55) (r := 2) h2062
  have h2064 := split_prime (n := 6332940369) (s := 12311552000) (p := 53) (r := 2) (by decide) h2063 (fun _ => h2046)
  have h2065 := advance_search (n := 6332940369) (s := 12311552000) (p := 49) (r := 2) h2064
  have h2066 := split_prime (n := 6332940369) (s := 12311552000) (p := 47) (r := 2) (by decide) h2065 (fun _ => h2045)
  have h2067 := advance_search (n := 6332940369) (s := 12311552000) (p := 45) (r := 2) h2066
  have h2068 := power 147277683 279808000 43 2 3 (by decide +kernel)
  have h2069 := split_power (n := 147277683) (s := 279808000) (p := 43) (e := 1) (r := 3) h2067 h2068
  have h2070 := power 6922051101 13430784000 53 1 2 (by decide +kernel)
  have h2071 := power 6922051101 13430784000 59 1 2 (by decide +kernel)
  have h2072 := power 6922051101 13430784000 61 1 2 (by decide +kernel)
  have h2073 := power 6922051101 13430784000 67 1 2 (by decide +kernel)
  have h2074 := scan 6922051101 13430784000 69 3 (by decide +kernel)
  have h2075 := split_prime (n := 6922051101) (s := 13430784000) (p := 67) (r := 2) (by decide) h2074 (fun _ => h2073)
  have h2076 := advance_search (n := 6922051101) (s := 13430784000) (p := 63) (r := 2) h2075
  have h2077 := split_prime (n := 6922051101) (s := 13430784000) (p := 61) (r := 2) (by decide) h2076 (fun _ => h2072)
  have h2078 := split_prime (n := 6922051101) (s := 13430784000) (p := 59) (r := 2) (by decide) h2077 (fun _ => h2071)
  have h2079 := advance_search (n := 6922051101) (s := 13430784000) (p := 55) (r := 2) h2078
  have h2080 := split_prime (n := 6922051101) (s := 13430784000) (p := 53) (r := 2) (by decide) h2079 (fun _ => h2070)
  have h2081 := advance_search (n := 6922051101) (s := 13430784000) (p := 49) (r := 2) h2080
  have h2082 := power 147277683 279808000 47 2 3 (by decide +kernel)
  have h2083 := split_power (n := 147277683) (s := 279808000) (p := 47) (e := 1) (r := 3) h2081 h2082
  have h2084 := power 147277683 279808000 53 1 3 (by decide +kernel)
  have h2085 := power 147277683 279808000 59 1 3 (by decide +kernel)
  have h2086 := scan 147277683 279808000 61 4 (by decide +kernel)
  have h2087 := split_prime (n := 147277683) (s := 279808000) (p := 59) (r := 3) (by decide) h2086 (fun _ => h2085)
  have h2088 := advance_search (n := 147277683) (s := 279808000) (p := 55) (r := 3) h2087
  have h2089 := split_prime (n := 147277683) (s := 279808000) (p := 53) (r := 3) (by decide) h2088 (fun _ => h2084)
  have h2090 := advance_search (n := 147277683) (s := 279808000) (p := 49) (r := 3) h2089
  have h2091 := split_prime (n := 147277683) (s := 279808000) (p := 47) (r := 3) (by decide) h2090 (fun _ => h2083)
  have h2092 := advance_search (n := 147277683) (s := 279808000) (p := 45) (r := 3) h2091
  have h2093 := split_prime (n := 147277683) (s := 279808000) (p := 43) (r := 3) (by decide) h2092 (fun _ => h2069)
  have h2094 := split_prime (n := 147277683) (s := 279808000) (p := 41) (r := 3) (by decide) h2093 (fun _ => h2044)
  have h2095 := advance_search (n := 147277683) (s := 279808000) (p := 39) (r := 3) h2094
  have h2096 := split_prime (n := 147277683) (s := 279808000) (p := 37) (r := 3) (by decide) h2095 (fun _ => h2043)
  have h2097 := advance_search (n := 147277683) (s := 279808000) (p := 33) (r := 3) h2096
  have h2098 := power 4750893 8744000 31 2 4 (by decide +kernel)
  have h2099 := split_power (n := 4750893) (s := 8744000) (p := 31) (e := 1) (r := 4) h2097 h2098
  have h2100 := power 4750893 8744000 37 1 4 (by decide +kernel)
  have h2101 := power 4750893 8744000 41 1 4 (by decide +kernel)
  have h2102 := power 204288399 384736000 47 1 3 (by decide +kernel)
  have h2103 := scan 204288399 384736000 49 4 (by decide +kernel)
  have h2104 := split_prime (n := 204288399) (s := 384736000) (p := 47) (r := 3) (by decide) h2103 (fun _ => h2102)
  have h2105 := advance_search (n := 204288399) (s := 384736000) (p := 45) (r := 3) h2104
  have h2106 := power 4750893 8744000 43 2 4 (by decide +kernel)
  have h2107 := split_power (n := 4750893) (s := 8744000) (p := 43) (e := 1) (r := 4) h2105 h2106
  have h2108 := scan 4750893 8744000 45 5 (by decide +kernel)
  have h2109 := split_prime (n := 4750893) (s := 8744000) (p := 43) (r := 4) (by decide) h2108 (fun _ => h2107)
  have h2110 := split_prime (n := 4750893) (s := 8744000) (p := 41) (r := 4) (by decide) h2109 (fun _ => h2101)
  have h2111 := advance_search (n := 4750893) (s := 8744000) (p := 39) (r := 4) h2110
  have h2112 := split_prime (n := 4750893) (s := 8744000) (p := 37) (r := 4) (by decide) h2111 (fun _ => h2100)
  have h2113 := advance_search (n := 4750893) (s := 8744000) (p := 33) (r := 4) h2112
  have h2114 := split_prime (n := 4750893) (s := 8744000) (p := 31) (r := 4) (by decide) h2113 (fun _ => h2099)
  have h2115 := split_prime (n := 4750893) (s := 8744000) (p := 29) (r := 4) (by decide) h2114 (fun _ => h2042)
  have h2116 := advance_search (n := 4750893) (s := 8744000) (p := 25) (r := 4) h2115
  have h2117 := split_prime (n := 4750893) (s := 8744000) (p := 23) (r := 4) (by decide) h2116 (fun _ => h1997)
  have h2118 := advance_search (n := 4750893) (s := 8744000) (p := 21) (r := 4) h2117
  have h2119 := power 250047 437200 19 2 5 (by decide +kernel)
  have h2120 := split_power (n := 250047) (s := 437200) (p := 19) (e := 1) (r := 5) h2118 h2119
  have h2121 := power 166781349 314784000 31 1 3 (by decide +kernel)
  have h2122 := power 166781349 314784000 37 1 3 (by decide +kernel)
  have h2123 := scan 166781349 314784000 39 4 (by decide +kernel)
  have h2124 := split_prime (n := 166781349) (s := 314784000) (p := 37) (r := 3) (by decide) h2123 (fun _ => h2122)
  have h2125 := advance_search (n := 166781349) (s := 314784000) (p := 33) (r := 3) h2124
  have h2126 := split_prime (n := 166781349) (s := 314784000) (p := 31) (r := 3) (by decide) h2125 (fun _ => h2121)
  have h2127 := power 5751081 10492800 29 2 4 (by decide +kernel)
  have h2128 := split_power (n := 5751081) (s := 10492800) (p := 29) (e := 1) (r := 4) h2126 h2127
  have h2129 := power 6596489907 12759244800 41 1 2 (by decide +kernel)
  have h2130 := power 6596489907 12759244800 43 1 2 (by decide +kernel)
  have h2131 := power 6596489907 12759244800 47 1 2 (by decide +kernel)
  have h2132 := scan 6596489907 12759244800 49 3 (by decide +kernel)
  have h2133 := split_prime (n := 6596489907) (s := 12759244800) (p := 47) (r := 2) (by decide) h2132 (fun _ => h2131)
  have h2134 := advance_search (n := 6596489907) (s := 12759244800) (p := 45) (r := 2) h2133
  have h2135 := split_prime (n := 6596489907) (s := 12759244800) (p := 43) (r := 2) (by decide) h2134 (fun _ => h2130)
  have h2136 := split_prime (n := 6596489907) (s := 12759244800) (p := 41) (r := 2) (by decide) h2135 (fun _ => h2129)
  have h2137 := advance_search (n := 6596489907) (s := 12759244800) (p := 39) (r := 2) h2136
  have h2138 := power 178283511 335769600 37 2 3 (by decide +kernel)
  have h2139 := split_power (n := 178283511) (s := 335769600) (p := 37) (e := 1) (r := 3) h2137 h2138
  have h2140 := power 178283511 335769600 41 1 3 (by decide +kernel)
  have h2141 := power 178283511 335769600 43 1 3 (by decide +kernel)
  have h2142 := scan 178283511 335769600 45 4 (by decide +kernel)
  have h2143 := split_prime (n := 178283511) (s := 335769600) (p := 43) (r := 3) (by decide) h2142 (fun _ => h2141)
  have h2144 := split_prime (n := 178283511) (s := 335769600) (p := 41) (r := 3) (by decide) h2143 (fun _ => h2140)
  have h2145 := advance_search (n := 178283511) (s := 335769600) (p := 39) (r := 3) h2144
  have h2146 := split_prime (n := 178283511) (s := 335769600) (p := 37) (r := 3) (by decide) h2145 (fun _ => h2139)
  have h2147 := advance_search (n := 178283511) (s := 335769600) (p := 33) (r := 3) h2146
  have h2148 := power 5751081 10492800 31 2 4 (by decide +kernel)
  have h2149 := split_power (n := 5751081) (s := 10492800) (p := 31) (e := 1) (r := 4) h2147 h2148
  have h2150 := power 5751081 10492800 37 1 4 (by decide +kernel)
  have h2151 := scan 5751081 10492800 39 5 (by decide +kernel)
  have h2152 := split_prime (n := 5751081) (s := 10492800) (p := 37) (r := 4) (by decide) h2151 (fun _ => h2150)
  have h2153 := advance_search (n := 5751081) (s := 10492800) (p := 33) (r := 4) h2152
  have h2154 := split_prime (n := 5751081) (s := 10492800) (p := 31) (r := 4) (by decide) h2153 (fun _ => h2149)
  have h2155 := split_prime (n := 5751081) (s := 10492800) (p := 29) (r := 4) (by decide) h2154 (fun _ => h2128)
  have h2156 := advance_search (n := 5751081) (s := 10492800) (p := 25) (r := 4) h2155
  have h2157 := power 250047 437200 23 2 5 (by decide +kernel)
  have h2158 := split_power (n := 250047) (s := 437200) (p := 23) (e := 1) (r := 5) h2156 h2157
  have h2159 := power 224792253 419712000 37 1 3 (by decide +kernel)
  have h2160 := scan 224792253 419712000 39 4 (by decide +kernel)
  have h2161 := split_prime (n := 224792253) (s := 419712000) (p := 37) (r := 3) (by decide) h2160 (fun _ => h2159)
  have h2162 := advance_search (n := 224792253) (s := 419712000) (p := 33) (r := 3) h2161
  have h2163 := power 7251363 13116000 31 2 4 (by decide +kernel)
  have h2164 := split_power (n := 7251363) (s := 13116000) (p := 31) (e := 1) (r := 4) h2162 h2163
  have h2165 := scan 7251363 13116000 33 5 (by decide +kernel)
  have h2166 := split_prime (n := 7251363) (s := 13116000) (p := 31) (r := 4) (by decide) h2165 (fun _ => h2164)
  have h2167 := power 250047 437200 29 2 5 (by decide +kernel)
  have h2168 := split_power (n := 250047) (s := 437200) (p := 29) (e := 1) (r := 5) h2166 h2167
  have h2169 := scan 250047 437200 31 6 (by decide +kernel)
  have h2170 := split_prime (n := 250047) (s := 437200) (p := 29) (r := 5) (by decide) h2169 (fun _ => h2168)
  have h2171 := advance_search (n := 250047) (s := 437200) (p := 25) (r := 5) h2170
  have h2172 := split_prime (n := 250047) (s := 437200) (p := 23) (r := 5) (by decide) h2171 (fun _ => h2158)
  have h2173 := advance_search (n := 250047) (s := 437200) (p := 21) (r := 5) h2172
  have h2174 := split_prime (n := 250047) (s := 437200) (p := 19) (r := 5) (by decide) h2173 (fun _ => h2120)
  have h2175 := split_prime (n := 250047) (s := 437200) (p := 17) (r := 5) (by decide) h2174 (fun _ => h1962)
  have h2176 := advance_search (n := 250047) (s := 437200) (p := 15) (r := 5) h2175
  have h2177 := split_prime (n := 250047) (s := 437200) (p := 13) (r := 5) (by decide) h2176 (fun _ => h1961)
  have h2178 := split_prime (n := 250047) (s := 437200) (p := 11) (r := 5) (by decide) h2177 (fun _ => h1960)
  have h2179 := advance_search (n := 250047) (s := 437200) (p := 9) (r := 5) h2178
  have h2180 := power 1750329 3061493 11 1 5 (by decide +kernel)
  have h2181 := power 1750329 3061493 13 1 5 (by decide +kernel)
  have h2182 := power 1750329 3061493 17 1 5 (by decide +kernel)
  have h2183 := power 33256251 61229860 23 1 4 (by decide +kernel)
  have h2184 := power 33256251 61229860 29 1 4 (by decide +kernel)
  have h2185 := power 33256251 61229860 31 1 4 (by decide +kernel)
  have h2186 := power 33256251 61229860 37 1 4 (by decide +kernel)
  have h2187 := power 33256251 61229860 41 1 4 (by decide +kernel)
  have h2188 := power 33256251 61229860 43 1 4 (by decide +kernel)
  have h2189 := scan 33256251 61229860 45 5 (by decide +kernel)
  have h2190 := split_prime (n := 33256251) (s := 61229860) (p := 43) (r := 4) (by decide) h2189 (fun _ => h2188)
  have h2191 := split_prime (n := 33256251) (s := 61229860) (p := 41) (r := 4) (by decide) h2190 (fun _ => h2187)
  have h2192 := advance_search (n := 33256251) (s := 61229860) (p := 39) (r := 4) h2191
  have h2193 := split_prime (n := 33256251) (s := 61229860) (p := 37) (r := 4) (by decide) h2192 (fun _ => h2186)
  have h2194 := advance_search (n := 33256251) (s := 61229860) (p := 33) (r := 4) h2193
  have h2195 := split_prime (n := 33256251) (s := 61229860) (p := 31) (r := 4) (by decide) h2194 (fun _ => h2185)
  have h2196 := split_prime (n := 33256251) (s := 61229860) (p := 29) (r := 4) (by decide) h2195 (fun _ => h2184)
  have h2197 := advance_search (n := 33256251) (s := 61229860) (p := 25) (r := 4) h2196
  have h2198 := split_prime (n := 33256251) (s := 61229860) (p := 23) (r := 4) (by decide) h2197 (fun _ => h2183)
  have h2199 := advance_search (n := 33256251) (s := 61229860) (p := 21) (r := 4) h2198
  have h2200 := power 1750329 3061493 19 2 5 (by decide +kernel)
  have h2201 := split_power (n := 1750329) (s := 3061493) (p := 19) (e := 1) (r := 5) h2199 h2200
  have h2202 := power 40257567 73475832 29 1 4 (by decide +kernel)
  have h2203 := power 40257567 73475832 31 1 4 (by decide +kernel)
  have h2204 := scan 40257567 73475832 33 5 (by decide +kernel)
  have h2205 := split_prime (n := 40257567) (s := 73475832) (p := 31) (r := 4) (by decide) h2204 (fun _ => h2203)
  have h2206 := split_prime (n := 40257567) (s := 73475832) (p := 29) (r := 4) (by decide) h2205 (fun _ => h2202)
  have h2207 := advance_search (n := 40257567) (s := 73475832) (p := 25) (r := 4) h2206
  have h2208 := power 1750329 3061493 23 2 5 (by decide +kernel)
  have h2209 := split_power (n := 1750329) (s := 3061493) (p := 23) (e := 1) (r := 5) h2207 h2208
  have h2210 := power 1750329 3061493 29 1 5 (by decide +kernel)
  have h2211 := scan 1750329 3061493 31 6 (by decide +kernel)
  have h2212 := split_prime (n := 1750329) (s := 3061493) (p := 29) (r := 5) (by decide) h2211 (fun _ => h2210)
  have h2213 := advance_search (n := 1750329) (s := 3061493) (p := 25) (r := 5) h2212
  have h2214 := split_prime (n := 1750329) (s := 3061493) (p := 23) (r := 5) (by decide) h2213 (fun _ => h2209)
  have h2215 := advance_search (n := 1750329) (s := 3061493) (p := 21) (r := 5) h2214
  have h2216 := split_prime (n := 1750329) (s := 3061493) (p := 19) (r := 5) (by decide) h2215 (fun _ => h2201)
  have h2217 := split_prime (n := 1750329) (s := 3061493) (p := 17) (r := 5) (by decide) h2216 (fun _ => h2182)
  have h2218 := advance_search (n := 1750329) (s := 3061493) (p := 15) (r := 5) h2217
  have h2219 := split_prime (n := 1750329) (s := 3061493) (p := 13) (r := 5) (by decide) h2218 (fun _ => h2181)
  have h2220 := split_prime (n := 1750329) (s := 3061493) (p := 11) (r := 5) (by decide) h2219 (fun _ => h2180)
  have h2221 := advance_search (n := 1750329) (s := 3061493) (p := 9) (r := 5) h2220
  have h2222 := power 729 1093 7 5 6 (by decide +kernel)
  have h2223 := split_power (n := 729) (s := 1093) (p := 7) (e := 4) (r := 6) h2221 h2222
  have h2224 := split_power (n := 729) (s := 1093) (p := 7) (e := 3) (r := 6) h2179 h2223
  have h2225 := split_power (n := 729) (s := 1093) (p := 7) (e := 2) (r := 6) h1959 h2224
  have h2226 := split_power (n := 729) (s := 1093) (p := 7) (e := 1) (r := 6) h1907 h2225
  have h2227 := scan 1772199 3305232 19 4 (by decide +kernel)
  have h2228 := power 572420277 1127451360 67 1 2 (by decide +kernel)
  have h2229 := power 572420277 1127451360 71 1 2 (by decide +kernel)
  have h2230 := power 572420277 1127451360 73 1 2 (by decide +kernel)
  have h2231 := power 572420277 1127451360 79 1 2 (by decide +kernel)
  have h2232 := power 572420277 1127451360 83 1 2 (by decide +kernel)
  have h2233 := power 572420277 1127451360 89 1 2 (by decide +kernel)
  have h2234 := power 572420277 1127451360 97 1 2 (by decide +kernel)
  have h2235 := power 572420277 1127451360 101 1 2 (by decide +kernel)
  have h2236 := power 572420277 1127451360 103 1 2 (by decide +kernel)
  have h2237 := power 572420277 1127451360 107 1 2 (by decide +kernel)
  have h2238 := power 572420277 1127451360 109 1 2 (by decide +kernel)
  have h2239 := power 572420277 1127451360 113 1 2 (by decide +kernel)
  have h2240 := power 572420277 1127451360 127 1 2 (by decide +kernel)
  have h2241 := power 572420277 1127451360 131 1 2 (by decide +kernel)
  have h2242 := power 572420277 1127451360 137 1 2 (by decide +kernel)
  have h2243 := power 572420277 1127451360 139 1 2 (by decide +kernel)
  have h2244 := power 572420277 1127451360 149 1 2 (by decide +kernel)
  have h2245 := power 572420277 1127451360 151 1 2 (by decide +kernel)
  have h2246 := power 572420277 1127451360 157 1 2 (by decide +kernel)
  have h2247 := power 572420277 1127451360 163 1 2 (by decide +kernel)
  have h2248 := scan 572420277 1127451360 165 3 (by decide +kernel)
  have h2249 := split_prime (n := 572420277) (s := 1127451360) (p := 163) (r := 2) (by decide) h2248 (fun _ => h2247)
  have h2250 := advance_search (n := 572420277) (s := 1127451360) (p := 159) (r := 2) h2249
  have h2251 := split_prime (n := 572420277) (s := 1127451360) (p := 157) (r := 2) (by decide) h2250 (fun _ => h2246)
  have h2252 := advance_search (n := 572420277) (s := 1127451360) (p := 153) (r := 2) h2251
  have h2253 := split_prime (n := 572420277) (s := 1127451360) (p := 151) (r := 2) (by decide) h2252 (fun _ => h2245)
  have h2254 := split_prime (n := 572420277) (s := 1127451360) (p := 149) (r := 2) (by decide) h2253 (fun _ => h2244)
  have h2255 := advance_search (n := 572420277) (s := 1127451360) (p := 141) (r := 2) h2254
  have h2256 := split_prime (n := 572420277) (s := 1127451360) (p := 139) (r := 2) (by decide) h2255 (fun _ => h2243)
  have h2257 := split_prime (n := 572420277) (s := 1127451360) (p := 137) (r := 2) (by decide) h2256 (fun _ => h2242)
  have h2258 := advance_search (n := 572420277) (s := 1127451360) (p := 133) (r := 2) h2257
  have h2259 := split_prime (n := 572420277) (s := 1127451360) (p := 131) (r := 2) (by decide) h2258 (fun _ => h2241)
  have h2260 := advance_search (n := 572420277) (s := 1127451360) (p := 129) (r := 2) h2259
  have h2261 := split_prime (n := 572420277) (s := 1127451360) (p := 127) (r := 2) (by decide) h2260 (fun _ => h2240)
  have h2262 := advance_search (n := 572420277) (s := 1127451360) (p := 115) (r := 2) h2261
  have h2263 := split_prime (n := 572420277) (s := 1127451360) (p := 113) (r := 2) (by decide) h2262 (fun _ => h2239)
  have h2264 := advance_search (n := 572420277) (s := 1127451360) (p := 111) (r := 2) h2263
  have h2265 := split_prime (n := 572420277) (s := 1127451360) (p := 109) (r := 2) (by decide) h2264 (fun _ => h2238)
  have h2266 := split_prime (n := 572420277) (s := 1127451360) (p := 107) (r := 2) (by decide) h2265 (fun _ => h2237)
  have h2267 := advance_search (n := 572420277) (s := 1127451360) (p := 105) (r := 2) h2266
  have h2268 := split_prime (n := 572420277) (s := 1127451360) (p := 103) (r := 2) (by decide) h2267 (fun _ => h2236)
  have h2269 := split_prime (n := 572420277) (s := 1127451360) (p := 101) (r := 2) (by decide) h2268 (fun _ => h2235)
  have h2270 := advance_search (n := 572420277) (s := 1127451360) (p := 99) (r := 2) h2269
  have h2271 := split_prime (n := 572420277) (s := 1127451360) (p := 97) (r := 2) (by decide) h2270 (fun _ => h2234)
  have h2272 := advance_search (n := 572420277) (s := 1127451360) (p := 91) (r := 2) h2271
  have h2273 := split_prime (n := 572420277) (s := 1127451360) (p := 89) (r := 2) (by decide) h2272 (fun _ => h2233)
  have h2274 := advance_search (n := 572420277) (s := 1127451360) (p := 85) (r := 2) h2273
  have h2275 := split_prime (n := 572420277) (s := 1127451360) (p := 83) (r := 2) (by decide) h2274 (fun _ => h2232)
  have h2276 := advance_search (n := 572420277) (s := 1127451360) (p := 81) (r := 2) h2275
  have h2277 := split_prime (n := 572420277) (s := 1127451360) (p := 79) (r := 2) (by decide) h2276 (fun _ => h2231)
  have h2278 := advance_search (n := 572420277) (s := 1127451360) (p := 75) (r := 2) h2277
  have h2279 := split_prime (n := 572420277) (s := 1127451360) (p := 73) (r := 2) (by decide) h2278 (fun _ => h2230)
  have h2280 := split_prime (n := 572420277) (s := 1127451360) (p := 71) (r := 2) (by decide) h2279 (fun _ => h2229)
  have h2281 := advance_search (n := 572420277) (s := 1127451360) (p := 69) (r := 2) h2280
  have h2282 := split_prime (n := 572420277) (s := 1127451360) (p := 67) (r := 2) (by decide) h2281 (fun _ => h2228)
  have h2283 := advance_search (n := 572420277) (s := 1127451360) (p := 65) (r := 2) h2282
  have h2284 := split_jump (n := 572420277) (s := 1127451360) (p := 21) (B := 63) (r := 2) (by decide) (by decide) h2283
  have h2285 := power 30127383 56372568 19 2 3 (by decide +kernel)
  have h2286 := split_power (n := 30127383) (s := 56372568) (p := 19) (e := 1) (r := 3) h2284 h2285
  have h2287 := power 30127383 56372568 23 1 3 (by decide +kernel)
  have h2288 := power 30127383 56372568 29 1 3 (by decide +kernel)
  have h2289 := power 933948873 1803922176 37 1 2 (by decide +kernel)
  have h2290 := scan 933948873 1803922176 39 3 (by decide +kernel)
  have h2291 := split_prime (n := 933948873) (s := 1803922176) (p := 37) (r := 2) (by decide) h2290 (fun _ => h2289)
  have h2292 := advance_search (n := 933948873) (s := 1803922176) (p := 33) (r := 2) h2291
  have h2293 := power 30127383 56372568 31 2 3 (by decide +kernel)
  have h2294 := split_power (n := 30127383) (s := 56372568) (p := 31) (e := 1) (r := 3) h2292 h2293
  have h2295 := scan 30127383 56372568 33 4 (by decide +kernel)
  have h2296 := split_prime (n := 30127383) (s := 56372568) (p := 31) (r := 3) (by decide) h2295 (fun _ => h2294)
  have h2297 := split_prime (n := 30127383) (s := 56372568) (p := 29) (r := 3) (by decide) h2296 (fun _ => h2288)
  have h2298 := advance_search (n := 30127383) (s := 56372568) (p := 25) (r := 3) h2297
  have h2299 := split_prime (n := 30127383) (s := 56372568) (p := 23) (r := 3) (by decide) h2298 (fun _ => h2287)
  have h2300 := advance_search (n := 30127383) (s := 56372568) (p := 21) (r := 3) h2299
  have h2301 := split_prime (n := 30127383) (s := 56372568) (p := 19) (r := 3) (by decide) h2300 (fun _ => h2286)
  have h2302 := power 104247 183624 17 3 4 (by decide +kernel)
  have h2303 := split_power (n := 104247) (s := 183624) (p := 17) (e := 2) (r := 4) h2301 h2302
  have h2304 := split_power (n := 104247) (s := 183624) (p := 17) (e := 1) (r := 4) h2227 h2303
  have h2305 := power 45555939 88139520 31 1 2 (by decide +kernel)
  have h2306 := power 45555939 88139520 37 1 2 (by decide +kernel)
  have h2307 := power 45555939 88139520 41 1 2 (by decide +kernel)
  have h2308 := power 45555939 88139520 43 1 2 (by decide +kernel)
  have h2309 := power 45555939 88139520 47 1 2 (by decide +kernel)
  have h2310 := power 45555939 88139520 53 1 2 (by decide +kernel)
  have h2311 := power 45555939 88139520 59 1 2 (by decide +kernel)
  have h2312 := power 45555939 88139520 61 1 2 (by decide +kernel)
  have h2313 := power 45555939 88139520 67 1 2 (by decide +kernel)
  have h2314 := scan 45555939 88139520 69 3 (by decide +kernel)
  have h2315 := split_prime (n := 45555939) (s := 88139520) (p := 67) (r := 2) (by decide) h2314 (fun _ => h2313)
  have h2316 := advance_search (n := 45555939) (s := 88139520) (p := 63) (r := 2) h2315
  have h2317 := split_prime (n := 45555939) (s := 88139520) (p := 61) (r := 2) (by decide) h2316 (fun _ => h2312)
  have h2318 := split_prime (n := 45555939) (s := 88139520) (p := 59) (r := 2) (by decide) h2317 (fun _ => h2311)
  have h2319 := advance_search (n := 45555939) (s := 88139520) (p := 55) (r := 2) h2318
  have h2320 := split_prime (n := 45555939) (s := 88139520) (p := 53) (r := 2) (by decide) h2319 (fun _ => h2310)
  have h2321 := advance_search (n := 45555939) (s := 88139520) (p := 49) (r := 2) h2320
  have h2322 := split_prime (n := 45555939) (s := 88139520) (p := 47) (r := 2) (by decide) h2321 (fun _ => h2309)
  have h2323 := advance_search (n := 45555939) (s := 88139520) (p := 45) (r := 2) h2322
  have h2324 := split_prime (n := 45555939) (s := 88139520) (p := 43) (r := 2) (by decide) h2323 (fun _ => h2308)
  have h2325 := split_prime (n := 45555939) (s := 88139520) (p := 41) (r := 2) (by decide) h2324 (fun _ => h2307)
  have h2326 := advance_search (n := 45555939) (s := 88139520) (p := 39) (r := 2) h2325
  have h2327 := split_prime (n := 45555939) (s := 88139520) (p := 37) (r := 2) (by decide) h2326 (fun _ => h2306)
  have h2328 := advance_search (n := 45555939) (s := 88139520) (p := 33) (r := 2) h2327
  have h2329 := split_prime (n := 45555939) (s := 88139520) (p := 31) (r := 2) (by decide) h2328 (fun _ => h2305)
  have h2330 := split_jump (n := 45555939) (s := 88139520) (p := 25) (B := 29) (r := 2) (by decide) (by decide) h2329
  have h2331 := power 1047786597 2030881440 37 1 2 (by decide +kernel)
  have h2332 := power 1047786597 2030881440 41 1 2 (by decide +kernel)
  have h2333 := power 1047786597 2030881440 43 1 2 (by decide +kernel)
  have h2334 := power 1047786597 2030881440 47 1 2 (by decide +kernel)
  have h2335 := power 1047786597 2030881440 53 1 2 (by decide +kernel)
  have h2336 := power 1047786597 2030881440 59 1 2 (by decide +kernel)
  have h2337 := power 1047786597 2030881440 61 1 2 (by decide +kernel)
  have h2338 := scan 1047786597 2030881440 63 3 (by decide +kernel)
  have h2339 := split_prime (n := 1047786597) (s := 2030881440) (p := 61) (r := 2) (by decide) h2338 (fun _ => h2337)
  have h2340 := split_prime (n := 1047786597) (s := 2030881440) (p := 59) (r := 2) (by decide) h2339 (fun _ => h2336)
  have h2341 := advance_search (n := 1047786597) (s := 2030881440) (p := 55) (r := 2) h2340
  have h2342 := split_prime (n := 1047786597) (s := 2030881440) (p := 53) (r := 2) (by decide) h2341 (fun _ => h2335)
  have h2343 := advance_search (n := 1047786597) (s := 2030881440) (p := 49) (r := 2) h2342
  have h2344 := split_prime (n := 1047786597) (s := 2030881440) (p := 47) (r := 2) (by decide) h2343 (fun _ => h2334)
  have h2345 := advance_search (n := 1047786597) (s := 2030881440) (p := 45) (r := 2) h2344
  have h2346 := split_prime (n := 1047786597) (s := 2030881440) (p := 43) (r := 2) (by decide) h2345 (fun _ => h2333)
  have h2347 := split_prime (n := 1047786597) (s := 2030881440) (p := 41) (r := 2) (by decide) h2346 (fun _ => h2332)
  have h2348 := advance_search (n := 1047786597) (s := 2030881440) (p := 39) (r := 2) h2347
  have h2349 := split_prime (n := 1047786597) (s := 2030881440) (p := 37) (r := 2) (by decide) h2348 (fun _ => h2331)
  have h2350 := advance_search (n := 1047786597) (s := 2030881440) (p := 33) (r := 2) h2349
  have h2351 := split_jump (n := 1047786597) (s := 2030881440) (p := 25) (B := 31) (r := 2) (by decide) (by decide) h2350
  have h2352 := power 1980693 3672480 23 3 3 (by decide +kernel)
  have h2353 := split_power (n := 1980693) (s := 3672480) (p := 23) (e := 2) (r := 3) h2351 h2352
  have h2354 := split_power (n := 1980693) (s := 3672480) (p := 23) (e := 1) (r := 3) h2330 h2353
  have h2355 := power 1780643007 3525580800 101 1 1 (by decide +kernel)
  have h2356 := power 1780643007 3525580800 103 1 1 (by decide +kernel)
  have h2357 := power 1780643007 3525580800 107 1 1 (by decide +kernel)
  have h2358 := power 1780643007 3525580800 109 1 1 (by decide +kernel)
  have h2359 := power 1780643007 3525580800 113 1 1 (by decide +kernel)
  have h2360 := scan 1780643007 3525580800 115 2 (by decide +kernel)
  have h2361 := split_prime (n := 1780643007) (s := 3525580800) (p := 113) (r := 1) (by decide) h2360 (fun _ => h2359)
  have h2362 := advance_search (n := 1780643007) (s := 3525580800) (p := 111) (r := 1) h2361
  have h2363 := split_prime (n := 1780643007) (s := 3525580800) (p := 109) (r := 1) (by decide) h2362 (fun _ => h2358)
  have h2364 := split_prime (n := 1780643007) (s := 3525580800) (p := 107) (r := 1) (by decide) h2363 (fun _ => h2357)
  have h2365 := advance_search (n := 1780643007) (s := 3525580800) (p := 105) (r := 1) h2364
  have h2366 := split_prime (n := 1780643007) (s := 3525580800) (p := 103) (r := 1) (by decide) h2365 (fun _ => h2356)
  have h2367 := split_prime (n := 1780643007) (s := 3525580800) (p := 101) (r := 1) (by decide) h2366 (fun _ => h2355)
  have h2368 := advance_search (n := 1780643007) (s := 3525580800) (p := 99) (r := 1) h2367
  have h2369 := split_jump (n := 1780643007) (s := 3525580800) (p := 33) (B := 97) (r := 1) (by decide) (by decide) h2368
  have h2370 := power 57440097 110174400 31 2 2 (by decide +kernel)
  have h2371 := split_power (n := 57440097) (s := 110174400) (p := 31) (e := 1) (r := 2) h2369 h2370
  have h2372 := power 57440097 110174400 37 1 2 (by decide +kernel)
  have h2373 := power 57440097 110174400 41 1 2 (by decide +kernel)
  have h2374 := power 57440097 110174400 43 1 2 (by decide +kernel)
  have h2375 := power 57440097 110174400 47 1 2 (by decide +kernel)
  have h2376 := scan 57440097 110174400 49 3 (by decide +kernel)
  have h2377 := split_prime (n := 57440097) (s := 110174400) (p := 47) (r := 2) (by decide) h2376 (fun _ => h2375)
  have h2378 := advance_search (n := 57440097) (s := 110174400) (p := 45) (r := 2) h2377
  have h2379 := split_prime (n := 57440097) (s := 110174400) (p := 43) (r := 2) (by decide) h2378 (fun _ => h2374)
  have h2380 := split_prime (n := 57440097) (s := 110174400) (p := 41) (r := 2) (by decide) h2379 (fun _ => h2373)
  have h2381 := advance_search (n := 57440097) (s := 110174400) (p := 39) (r := 2) h2380
  have h2382 := split_prime (n := 57440097) (s := 110174400) (p := 37) (r := 2) (by decide) h2381 (fun _ => h2372)
  have h2383 := advance_search (n := 57440097) (s := 110174400) (p := 33) (r := 2) h2382
  have h2384 := split_prime (n := 57440097) (s := 110174400) (p := 31) (r := 2) (by decide) h2383 (fun _ => h2371)
  have h2385 := power 1980693 3672480 29 2 3 (by decide +kernel)
  have h2386 := split_power (n := 1980693) (s := 3672480) (p := 29) (e := 1) (r := 3) h2384 h2385
  have h2387 := power 61401483 117519360 37 1 2 (by decide +kernel)
  have h2388 := scan 2517460803 4935813120 43 2 (by decide +kernel)
  have h2389 := power 61401483 117519360 41 2 2 (by decide +kernel)
  have h2390 := split_power (n := 61401483) (s := 117519360) (p := 41) (e := 1) (r := 2) h2388 h2389
  have h2391 := power 61401483 117519360 43 1 2 (by decide +kernel)
  have h2392 := power 61401483 117519360 47 1 2 (by decide +kernel)
  have h2393 := scan 61401483 117519360 49 3 (by decide +kernel)
  have h2394 := split_prime (n := 61401483) (s := 117519360) (p := 47) (r := 2) (by decide) h2393 (fun _ => h2392)
  have h2395 := advance_search (n := 61401483) (s := 117519360) (p := 45) (r := 2) h2394
  have h2396 := split_prime (n := 61401483) (s := 117519360) (p := 43) (r := 2) (by decide) h2395 (fun _ => h2391)
  have h2397 := split_prime (n := 61401483) (s := 117519360) (p := 41) (r := 2) (by decide) h2396 (fun _ => h2390)
  have h2398 := advance_search (n := 61401483) (s := 117519360) (p := 39) (r := 2) h2397
  have h2399 := split_prime (n := 61401483) (s := 117519360) (p := 37) (r := 2) (by decide) h2398 (fun _ => h2387)
  have h2400 := advance_search (n := 61401483) (s := 117519360) (p := 33) (r := 2) h2399
  have h2401 := power 1980693 3672480 31 2 3 (by decide +kernel)
  have h2402 := split_power (n := 1980693) (s := 3672480) (p := 31) (e := 1) (r := 3) h2400 h2401
  have h2403 := power 1980693 3672480 37 1 3 (by decide +kernel)
  have h2404 := scan 81208413 154244160 43 3 (by decide +kernel)
  have h2405 := power 1980693 3672480 41 2 3 (by decide +kernel)
  have h2406 := split_power (n := 1980693) (s := 3672480) (p := 41) (e := 1) (r := 3) h2404 h2405
  have h2407 := scan 1980693 3672480 43 4 (by decide +kernel)
  have h2408 := split_prime (n := 1980693) (s := 3672480) (p := 41) (r := 3) (by decide) h2407 (fun _ => h2406)
  have h2409 := advance_search (n := 1980693) (s := 3672480) (p := 39) (r := 3) h2408
  have h2410 := split_prime (n := 1980693) (s := 3672480) (p := 37) (r := 3) (by decide) h2409 (fun _ => h2403)
  have h2411 := advance_search (n := 1980693) (s := 3672480) (p := 33) (r := 3) h2410
  have h2412 := split_prime (n := 1980693) (s := 3672480) (p := 31) (r := 3) (by decide) h2411 (fun _ => h2402)
  have h2413 := split_prime (n := 1980693) (s := 3672480) (p := 29) (r := 3) (by decide) h2412 (fun _ => h2386)
  have h2414 := advance_search (n := 1980693) (s := 3672480) (p := 25) (r := 3) h2413
  have h2415 := split_prime (n := 1980693) (s := 3672480) (p := 23) (r := 3) (by decide) h2414 (fun _ => h2354)
  have h2416 := advance_search (n := 1980693) (s := 3672480) (p := 21) (r := 3) h2415
  have h2417 := scan 37633167 69960744 21 4 (by decide +kernel)
  have h2418 := power 715030173 1329437760 23 1 3 (by decide +kernel)
  have h2419 := power 715030173 1329437760 29 1 3 (by decide +kernel)
  have h2420 := scan 715030173 1329437760 31 4 (by decide +kernel)
  have h2421 := split_prime (n := 715030173) (s := 1329437760) (p := 29) (r := 3) (by decide) h2420 (fun _ => h2419)
  have h2422 := advance_search (n := 715030173) (s := 1329437760) (p := 25) (r := 3) h2421
  have h2423 := split_prime (n := 715030173) (s := 1329437760) (p := 23) (r := 3) (by decide) h2422 (fun _ => h2418)
  have h2424 := advance_search (n := 715030173) (s := 1329437760) (p := 21) (r := 3) h2423
  have h2425 := power 104247 183624 19 4 4 (by decide +kernel)
  have h2426 := split_power (n := 104247) (s := 183624) (p := 19) (e := 3) (r := 4) h2424 h2425
  have h2427 := split_power (n := 104247) (s := 183624) (p := 19) (e := 2) (r := 4) h2417 h2426
  have h2428 := split_power (n := 104247) (s := 183624) (p := 19) (e := 1) (r := 4) h2416 h2427
  have h2429 := power 2397681 4406976 29 1 3 (by decide +kernel)
  have h2430 := power 2397681 4406976 31 1 3 (by decide +kernel)
  have h2431 := scan 2397681 4406976 33 4 (by decide +kernel)
  have h2432 := split_prime (n := 2397681) (s := 4406976) (p := 31) (r := 3) (by decide) h2431 (fun _ => h2430)
  have h2433 := split_prime (n := 2397681) (s := 4406976) (p := 29) (r := 3) (by decide) h2432 (fun _ => h2429)
  have h2434 := advance_search (n := 2397681) (s := 4406976) (p := 25) (r := 3) h2433
  have h2435 := power 1599253227 3046322160 31 1 2 (by decide +kernel)
  have h2436 := scan 1599253227 3046322160 33 3 (by decide +kernel)
  have h2437 := split_prime (n := 1599253227) (s := 3046322160) (p := 31) (r := 2) (by decide) h2436 (fun _ => h2435)
  have h2438 := power 55146663 101544072 29 2 3 (by decide +kernel)
  have h2439 := split_power (n := 55146663) (s := 101544072) (p := 29) (e := 1) (r := 3) h2437 h2438
  have h2440 := power 1709546553 3249410304 37 1 2 (by decide +kernel)
  have h2441 := scan 1709546553 3249410304 39 3 (by decide +kernel)
  have h2442 := split_prime (n := 1709546553) (s := 3249410304) (p := 37) (r := 2) (by decide) h2441 (fun _ => h2440)
  have h2443 := advance_search (n := 1709546553) (s := 3249410304) (p := 33) (r := 2) h2442
  have h2444 := power 55146663 101544072 31 2 3 (by decide +kernel)
  have h2445 := split_power (n := 55146663) (s := 101544072) (p := 31) (e := 1) (r := 3) h2443 h2444
  have h2446 := scan 55146663 101544072 33 4 (by decide +kernel)
  have h2447 := split_prime (n := 55146663) (s := 101544072) (p := 31) (r := 3) (by decide) h2446 (fun _ => h2445)
  have h2448 := split_prime (n := 55146663) (s := 101544072) (p := 29) (r := 3) (by decide) h2447 (fun _ => h2439)
  have h2449 := advance_search (n := 55146663) (s := 101544072) (p := 25) (r := 3) h2448
  have h2450 := power 104247 183624 23 3 4 (by decide +kernel)
  have h2451 := split_power (n := 104247) (s := 183624) (p := 23) (e := 2) (r := 4) h2449 h2450
  have h2452 := split_power (n := 104247) (s := 183624) (p := 23) (e := 1) (r := 4) h2434 h2451
  have h2453 := scan 104247 183624 25 5 (by decide +kernel)
  have h2454 := split_prime (n := 104247) (s := 183624) (p := 23) (r := 4) (by decide) h2453 (fun _ => h2452)
  have h2455 := advance_search (n := 104247) (s := 183624) (p := 21) (r := 4) h2454
  have h2456 := split_prime (n := 104247) (s := 183624) (p := 19) (r := 4) (by decide) h2455 (fun _ => h2428)
  have h2457 := split_prime (n := 104247) (s := 183624) (p := 17) (r := 4) (by decide) h2456 (fun _ => h2304)
  have h2458 := advance_search (n := 104247) (s := 183624) (p := 15) (r := 4) h2457
  have h2459 := power 1355211 2400228 17 1 4 (by decide +kernel)
  have h2460 := power 25749009 48004560 23 1 3 (by decide +kernel)
  have h2461 := scan 25749009 48004560 25 4 (by decide +kernel)
  have h2462 := split_prime (n := 25749009) (s := 48004560) (p := 23) (r := 3) (by decide) h2461 (fun _ => h2460)
  have h2463 := advance_search (n := 25749009) (s := 48004560) (p := 21) (r := 3) h2462
  have h2464 := power 1355211 2400228 19 2 4 (by decide +kernel)
  have h2465 := split_power (n := 1355211) (s := 2400228) (p := 19) (e := 1) (r := 4) h2463 h2464
  have h2466 := scan 1355211 2400228 21 5 (by decide +kernel)
  have h2467 := split_prime (n := 1355211) (s := 2400228) (p := 19) (r := 4) (by decide) h2466 (fun _ => h2465)
  have h2468 := split_prime (n := 1355211) (s := 2400228) (p := 17) (r := 4) (by decide) h2467 (fun _ => h2459)
  have h2469 := advance_search (n := 1355211) (s := 2400228) (p := 15) (r := 4) h2468
  have h2470 := power 17617743 31216080 17 1 4 (by decide +kernel)
  have h2471 := power 334737117 624321600 23 1 3 (by decide +kernel)
  have h2472 := power 334737117 624321600 29 1 3 (by decide +kernel)
  have h2473 := power 10376850627 19978291200 37 1 2 (by decide +kernel)
  have h2474 := power 10376850627 19978291200 41 1 2 (by decide +kernel)
  have h2475 := scan 10376850627 19978291200 43 3 (by decide +kernel)
  have h2476 := split_prime (n := 10376850627) (s := 19978291200) (p := 41) (r := 2) (by decide) h2475 (fun _ => h2474)
  have h2477 := advance_search (n := 10376850627) (s := 19978291200) (p := 39) (r := 2) h2476
  have h2478 := split_prime (n := 10376850627) (s := 19978291200) (p := 37) (r := 2) (by decide) h2477 (fun _ => h2473)
  have h2479 := advance_search (n := 10376850627) (s := 19978291200) (p := 33) (r := 2) h2478
  have h2480 := power 334737117 624321600 31 2 3 (by decide +kernel)
  have h2481 := split_power (n := 334737117) (s := 624321600) (p := 31) (e := 1) (r := 3) h2479 h2480
  have h2482 := scan 334737117 624321600 33 4 (by decide +kernel)
  have h2483 := split_prime (n := 334737117) (s := 624321600) (p := 31) (r := 3) (by decide) h2482 (fun _ => h2481)
  have h2484 := split_prime (n := 334737117) (s := 624321600) (p := 29) (r := 3) (by decide) h2483 (fun _ => h2472)
  have h2485 := advance_search (n := 334737117) (s := 624321600) (p := 25) (r := 3) h2484
  have h2486 := split_prime (n := 334737117) (s := 624321600) (p := 23) (r := 3) (by decide) h2485 (fun _ => h2471)
  have h2487 := advance_search (n := 334737117) (s := 624321600) (p := 21) (r := 3) h2486
  have h2488 := power 17617743 31216080 19 2 4 (by decide +kernel)
  have h2489 := split_power (n := 17617743) (s := 31216080) (p := 19) (e := 1) (r := 4) h2487 h2488
  have h2490 := power 17617743 31216080 23 1 4 (by decide +kernel)
  have h2491 := scan 17617743 31216080 25 5 (by decide +kernel)
  have h2492 := split_prime (n := 17617743) (s := 31216080) (p := 23) (r := 4) (by decide) h2491 (fun _ => h2490)
  have h2493 := advance_search (n := 17617743) (s := 31216080) (p := 21) (r := 4) h2492
  have h2494 := split_prime (n := 17617743) (s := 31216080) (p := 19) (r := 4) (by decide) h2493 (fun _ => h2489)
  have h2495 := split_prime (n := 17617743) (s := 31216080) (p := 17) (r := 4) (by decide) h2494 (fun _ => h2470)
  have h2496 := advance_search (n := 17617743) (s := 31216080) (p := 15) (r := 4) h2495
  have h2497 := power 8019 13116 13 4 5 (by decide +kernel)
  have h2498 := split_power (n := 8019) (s := 13116) (p := 13) (e := 3) (r := 5) h2496 h2497
  have h2499 := split_power (n := 8019) (s := 13116) (p := 13) (e := 2) (r := 5) h2469 h2498
  have h2500 := split_power (n := 8019) (s := 13116) (p := 13) (e := 1) (r := 5) h2458 h2499
  have h2501 := power 8019 13116 17 1 5 (by decide +kernel)
  have h2502 := scan 8019 13116 19 6 (by decide +kernel)
  have h2503 := split_prime (n := 8019) (s := 13116) (p := 17) (r := 5) (by decide) h2502 (fun _ => h2501)
  have h2504 := advance_search (n := 8019) (s := 13116) (p := 15) (r := 5) h2503
  have h2505 := split_prime (n := 8019) (s := 13116) (p := 13) (r := 5) (by decide) h2504 (fun _ => h2500)
  have h2506 := scan 19494189 36632988 19 4 (by decide +kernel)
  have h2507 := power 331401213 624795962 19 1 3 (by decide +kernel)
  have h2508 := power 331401213 624795962 23 1 3 (by decide +kernel)
  have h2509 := power 331401213 624795962 29 1 3 (by decide +kernel)
  have h2510 := power 331401213 624795962 31 1 3 (by decide +kernel)
  have h2511 := power 331401213 624795962 37 1 3 (by decide +kernel)
  have h2512 := scan 331401213 624795962 39 4 (by decide +kernel)
  have h2513 := split_prime (n := 331401213) (s := 624795962) (p := 37) (r := 3) (by decide) h2512 (fun _ => h2511)
  have h2514 := advance_search (n := 331401213) (s := 624795962) (p := 33) (r := 3) h2513
  have h2515 := split_prime (n := 331401213) (s := 624795962) (p := 31) (r := 3) (by decide) h2514 (fun _ => h2510)
  have h2516 := split_prime (n := 331401213) (s := 624795962) (p := 29) (r := 3) (by decide) h2515 (fun _ => h2509)
  have h2517 := advance_search (n := 331401213) (s := 624795962) (p := 25) (r := 3) h2516
  have h2518 := split_prime (n := 331401213) (s := 624795962) (p := 23) (r := 3) (by decide) h2517 (fun _ => h2508)
  have h2519 := advance_search (n := 331401213) (s := 624795962) (p := 21) (r := 3) h2518
  have h2520 := split_prime (n := 331401213) (s := 624795962) (p := 19) (r := 3) (by decide) h2519 (fun _ => h2507)
  have h2521 := power 1146717 2035166 17 3 4 (by decide +kernel)
  have h2522 := split_power (n := 1146717) (s := 2035166) (p := 17) (e := 2) (r := 4) h2520 h2521
  have h2523 := split_power (n := 1146717) (s := 2035166) (p := 17) (e := 1) (r := 4) h2506 h2522
  have h2524 := power 1146717 2035166 19 1 4 (by decide +kernel)
  have h2525 := power 764860239 1465319520 31 1 2 (by decide +kernel)
  have h2526 := power 764860239 1465319520 37 1 2 (by decide +kernel)
  have h2527 := power 764860239 1465319520 41 1 2 (by decide +kernel)
  have h2528 := scan 764860239 1465319520 43 3 (by decide +kernel)
  have h2529 := split_prime (n := 764860239) (s := 1465319520) (p := 41) (r := 2) (by decide) h2528 (fun _ => h2527)
  have h2530 := advance_search (n := 764860239) (s := 1465319520) (p := 39) (r := 2) h2529
  have h2531 := split_prime (n := 764860239) (s := 1465319520) (p := 37) (r := 2) (by decide) h2530 (fun _ => h2526)
  have h2532 := advance_search (n := 764860239) (s := 1465319520) (p := 33) (r := 2) h2531
  have h2533 := split_prime (n := 764860239) (s := 1465319520) (p := 31) (r := 2) (by decide) h2532 (fun _ => h2525)
  have h2534 := power 26374491 48843984 29 2 3 (by decide +kernel)
  have h2535 := split_power (n := 26374491) (s := 48843984) (p := 29) (e := 1) (r := 3) h2533 h2534
  have h2536 := power 817609221 1563007488 37 1 2 (by decide +kernel)
  have h2537 := power 817609221 1563007488 41 1 2 (by decide +kernel)
  have h2538 := power 817609221 1563007488 43 1 2 (by decide +kernel)
  have h2539 := power 817609221 1563007488 47 1 2 (by decide +kernel)
  have h2540 := scan 817609221 1563007488 49 3 (by decide +kernel)
  have h2541 := split_prime (n := 817609221) (s := 1563007488) (p := 47) (r := 2) (by decide) h2540 (fun _ => h2539)
  have h2542 := advance_search (n := 817609221) (s := 1563007488) (p := 45) (r := 2) h2541
  have h2543 := split_prime (n := 817609221) (s := 1563007488) (p := 43) (r := 2) (by decide) h2542 (fun _ => h2538)
  have h2544 := split_prime (n := 817609221) (s := 1563007488) (p := 41) (r := 2) (by decide) h2543 (fun _ => h2537)
  have h2545 := advance_search (n := 817609221) (s := 1563007488) (p := 39) (r := 2) h2544
  have h2546 := split_prime (n := 817609221) (s := 1563007488) (p := 37) (r := 2) (by decide) h2545 (fun _ => h2536)
  have h2547 := advance_search (n := 817609221) (s := 1563007488) (p := 33) (r := 2) h2546
  have h2548 := power 26374491 48843984 31 2 3 (by decide +kernel)
  have h2549 := split_power (n := 26374491) (s := 48843984) (p := 31) (e := 1) (r := 3) h2547 h2548
  have h2550 := power 975856167 1856071392 41 1 2 (by decide +kernel)
  have h2551 := scan 975856167 1856071392 43 3 (by decide +kernel)
  have h2552 := split_prime (n := 975856167) (s := 1856071392) (p := 41) (r := 2) (by decide) h2551 (fun _ => h2550)
  have h2553 := advance_search (n := 975856167) (s := 1856071392) (p := 39) (r := 2) h2552
  have h2554 := power 26374491 48843984 37 2 3 (by decide +kernel)
  have h2555 := split_power (n := 26374491) (s := 48843984) (p := 37) (e := 1) (r := 3) h2553 h2554
  have h2556 := scan 26374491 48843984 39 4 (by decide +kernel)
  have h2557 := split_prime (n := 26374491) (s := 48843984) (p := 37) (r := 3) (by decide) h2556 (fun _ => h2555)
  have h2558 := advance_search (n := 26374491) (s := 48843984) (p := 33) (r := 3) h2557
  have h2559 := split_prime (n := 26374491) (s := 48843984) (p := 31) (r := 3) (by decide) h2558 (fun _ => h2549)
  have h2560 := split_prime (n := 26374491) (s := 48843984) (p := 29) (r := 3) (by decide) h2559 (fun _ => h2535)
  have h2561 := advance_search (n := 26374491) (s := 48843984) (p := 25) (r := 3) h2560
  have h2562 := power 17591785497 33763403940 31 1 2 (by decide +kernel)
  have h2563 := power 17591785497 33763403940 37 1 2 (by decide +kernel)
  have h2564 := scan 17591785497 33763403940 39 3 (by decide +kernel)
  have h2565 := split_prime (n := 17591785497) (s := 33763403940) (p := 37) (r := 2) (by decide) h2564 (fun _ => h2563)
  have h2566 := advance_search (n := 17591785497) (s := 33763403940) (p := 33) (r := 2) h2565
  have h2567 := split_prime (n := 17591785497) (s := 33763403940) (p := 31) (r := 2) (by decide) h2566 (fun _ => h2562)
  have h2568 := power 606613293 1125446798 29 2 3 (by decide +kernel)
  have h2569 := split_power (n := 606613293) (s := 1125446798) (p := 29) (e := 1) (r := 3) h2567 h2568
  have h2570 := power 18805012083 36014297536 37 1 2 (by decide +kernel)
  have h2571 := scan 18805012083 36014297536 39 3 (by decide +kernel)
  have h2572 := split_prime (n := 18805012083) (s := 36014297536) (p := 37) (r := 2) (by decide) h2571 (fun _ => h2570)
  have h2573 := advance_search (n := 18805012083) (s := 36014297536) (p := 33) (r := 2) h2572
  have h2574 := power 606613293 1125446798 31 2 3 (by decide +kernel)
  have h2575 := split_power (n := 606613293) (s := 1125446798) (p := 31) (e := 1) (r := 3) h2573 h2574
  have h2576 := scan 606613293 1125446798 33 4 (by decide +kernel)
  have h2577 := split_prime (n := 606613293) (s := 1125446798) (p := 31) (r := 3) (by decide) h2576 (fun _ => h2575)
  have h2578 := split_prime (n := 606613293) (s := 1125446798) (p := 29) (r := 3) (by decide) h2577 (fun _ => h2569)
  have h2579 := advance_search (n := 606613293) (s := 1125446798) (p := 25) (r := 3) h2578
  have h2580 := power 1146717 2035166 23 3 4 (by decide +kernel)
  have h2581 := split_power (n := 1146717) (s := 2035166) (p := 23) (e := 2) (r := 4) h2579 h2580
  have h2582 := split_power (n := 1146717) (s := 2035166) (p := 23) (e := 1) (r := 4) h2561 h2581
  have h2583 := power 1030898583 1953759360 37 1 2 (by decide +kernel)
  have h2584 := scan 1030898583 1953759360 39 3 (by decide +kernel)
  have h2585 := split_prime (n := 1030898583) (s := 1953759360) (p := 37) (r := 2) (by decide) h2584 (fun _ => h2583)
  have h2586 := advance_search (n := 1030898583) (s := 1953759360) (p := 33) (r := 2) h2585
  have h2587 := power 33254793 61054980 31 2 3 (by decide +kernel)
  have h2588 := split_power (n := 33254793) (s := 61054980) (p := 31) (e := 1) (r := 3) h2586 h2587
  have h2589 := scan 33254793 61054980 33 4 (by decide +kernel)
  have h2590 := split_prime (n := 33254793) (s := 61054980) (p := 31) (r := 3) (by decide) h2589 (fun _ => h2588)
  have h2591 := power 1146717 2035166 29 2 4 (by decide +kernel)
  have h2592 := split_power (n := 1146717) (s := 2035166) (p := 29) (e := 1) (r := 4) h2590 h2591
  have h2593 := scan 1146717 2035166 31 5 (by decide +kernel)
  have h2594 := split_prime (n := 1146717) (s := 2035166) (p := 29) (r := 4) (by decide) h2593 (fun _ => h2592)
  have h2595 := advance_search (n := 1146717) (s := 2035166) (p := 25) (r := 4) h2594
  have h2596 := split_prime (n := 1146717) (s := 2035166) (p := 23) (r := 4) (by decide) h2595 (fun _ => h2582)
  have h2597 := advance_search (n := 1146717) (s := 2035166) (p := 21) (r := 4) h2596
  have h2598 := split_prime (n := 1146717) (s := 2035166) (p := 19) (r := 4) (by decide) h2597 (fun _ => h2524)
  have h2599 := split_prime (n := 1146717) (s := 2035166) (p := 17) (r := 4) (by decide) h2598 (fun _ => h2523)
  have h2600 := advance_search (n := 1146717) (s := 2035166) (p := 15) (r := 4) h2599
  have h2601 := power 14907321 26602527 17 1 4 (by decide +kernel)
  have h2602 := power 14907321 26602527 19 1 4 (by decide +kernel)
  have h2603 := power 14907321 26602527 23 1 4 (by decide +kernel)
  have h2604 := scan 14907321 26602527 25 5 (by decide +kernel)
  have h2605 := split_prime (n := 14907321) (s := 26602527) (p := 23) (r := 4) (by decide) h2604 (fun _ => h2603)
  have h2606 := advance_search (n := 14907321) (s := 26602527) (p := 21) (r := 4) h2605
  have h2607 := split_prime (n := 14907321) (s := 26602527) (p := 19) (r := 4) (by decide) h2606 (fun _ => h2602)
  have h2608 := split_prime (n := 14907321) (s := 26602527) (p := 17) (r := 4) (by decide) h2607 (fun _ => h2601)
  have h2609 := advance_search (n := 14907321) (s := 26602527) (p := 15) (r := 4) h2608
  have h2610 := power 193795173 345978220 17 1 4 (by decide +kernel)
  have h2611 := power 193795173 345978220 19 1 4 (by decide +kernel)
  have h2612 := power 193795173 345978220 23 1 4 (by decide +kernel)
  have h2613 := scan 193795173 345978220 25 5 (by decide +kernel)
  have h2614 := split_prime (n := 193795173) (s := 345978220) (p := 23) (r := 4) (by decide) h2613 (fun _ => h2612)
  have h2615 := advance_search (n := 193795173) (s := 345978220) (p := 21) (r := 4) h2614
  have h2616 := split_prime (n := 193795173) (s := 345978220) (p := 19) (r := 4) (by decide) h2615 (fun _ => h2611)
  have h2617 := split_prime (n := 193795173) (s := 345978220) (p := 17) (r := 4) (by decide) h2616 (fun _ => h2610)
  have h2618 := advance_search (n := 193795173) (s := 345978220) (p := 15) (r := 4) h2617
  have h2619 := power 88209 145369 13 4 5 (by decide +kernel)
  have h2620 := split_power (n := 88209) (s := 145369) (p := 13) (e := 3) (r := 5) h2618 h2619
  have h2621 := split_power (n := 88209) (s := 145369) (p := 13) (e := 2) (r := 5) h2609 h2620
  have h2622 := split_power (n := 88209) (s := 145369) (p := 13) (e := 1) (r := 5) h2600 h2621
  have h2623 := scan 88209 145369 15 6 (by decide +kernel)
  have h2624 := split_prime (n := 88209) (s := 145369) (p := 13) (r := 5) (by decide) h2623 (fun _ => h2622)
  have h2625 := power 12613887 22402128 17 1 4 (by decide +kernel)
  have h2626 := power 239663853 448042560 23 1 3 (by decide +kernel)
  have h2627 := power 239663853 448042560 29 1 3 (by decide +kernel)
  have h2628 := power 7429579443 14337361920 37 1 2 (by decide +kernel)
  have h2629 := power 7429579443 14337361920 41 1 2 (by decide +kernel)
  have h2630 := power 7429579443 14337361920 43 1 2 (by decide +kernel)
  have h2631 := power 7429579443 14337361920 47 1 2 (by decide +kernel)
  have h2632 := scan 7429579443 14337361920 49 3 (by decide +kernel)
  have h2633 := split_prime (n := 7429579443) (s := 14337361920) (p := 47) (r := 2) (by decide) h2632 (fun _ => h2631)
  have h2634 := advance_search (n := 7429579443) (s := 14337361920) (p := 45) (r := 2) h2633
  have h2635 := split_prime (n := 7429579443) (s := 14337361920) (p := 43) (r := 2) (by decide) h2634 (fun _ => h2630)
  have h2636 := split_prime (n := 7429579443) (s := 14337361920) (p := 41) (r := 2) (by decide) h2635 (fun _ => h2629)
  have h2637 := advance_search (n := 7429579443) (s := 14337361920) (p := 39) (r := 2) h2636
  have h2638 := split_prime (n := 7429579443) (s := 14337361920) (p := 37) (r := 2) (by decide) h2637 (fun _ => h2628)
  have h2639 := advance_search (n := 7429579443) (s := 14337361920) (p := 33) (r := 2) h2638
  have h2640 := power 239663853 448042560 31 2 3 (by decide +kernel)
  have h2641 := split_power (n := 239663853) (s := 448042560) (p := 31) (e := 1) (r := 3) h2639 h2640
  have h2642 := scan 239663853 448042560 33 4 (by decide +kernel)
  have h2643 := split_prime (n := 239663853) (s := 448042560) (p := 31) (r := 3) (by decide) h2642 (fun _ => h2641)
  have h2644 := split_prime (n := 239663853) (s := 448042560) (p := 29) (r := 3) (by decide) h2643 (fun _ => h2627)
  have h2645 := advance_search (n := 239663853) (s := 448042560) (p := 25) (r := 3) h2644
  have h2646 := split_prime (n := 239663853) (s := 448042560) (p := 23) (r := 3) (by decide) h2645 (fun _ => h2626)
  have h2647 := advance_search (n := 239663853) (s := 448042560) (p := 21) (r := 3) h2646
  have h2648 := power 12613887 22402128 19 2 4 (by decide +kernel)
  have h2649 := split_power (n := 12613887) (s := 22402128) (p := 19) (e := 1) (r := 4) h2647 h2648
  have h2650 := power 12613887 22402128 23 1 4 (by decide +kernel)
  have h2651 := scan 12613887 22402128 25 5 (by decide +kernel)
  have h2652 := split_prime (n := 12613887) (s := 22402128) (p := 23) (r := 4) (by decide) h2651 (fun _ => h2650)
  have h2653 := advance_search (n := 12613887) (s := 22402128) (p := 21) (r := 4) h2652
  have h2654 := split_prime (n := 12613887) (s := 22402128) (p := 19) (r := 4) (by decide) h2653 (fun _ => h2649)
  have h2655 := split_prime (n := 12613887) (s := 22402128) (p := 17) (r := 4) (by decide) h2654 (fun _ => h2625)
  have h2656 := advance_search (n := 12613887) (s := 22402128) (p := 15) (r := 4) h2655
  have h2657 := power 970299 1600152 13 2 5 (by decide +kernel)
  have h2658 := split_power (n := 970299) (s := 1600152) (p := 13) (e := 1) (r := 5) h2656 h2657
  have h2659 := scan 970299 1600152 15 6 (by decide +kernel)
  have h2660 := split_prime (n := 970299) (s := 1600152) (p := 13) (r := 5) (by decide) h2659 (fun _ => h2658)
  have h2661 := power 138752757 246438710 17 1 4 (by decide +kernel)
  have h2662 := power 2636302383 4928774200 23 1 3 (by decide +kernel)
  have h2663 := power 2636302383 4928774200 29 1 3 (by decide +kernel)
  have h2664 := scan 2636302383 4928774200 31 4 (by decide +kernel)
  have h2665 := split_prime (n := 2636302383) (s := 4928774200) (p := 29) (r := 3) (by decide) h2664 (fun _ => h2663)
  have h2666 := advance_search (n := 2636302383) (s := 4928774200) (p := 25) (r := 3) h2665
  have h2667 := split_prime (n := 2636302383) (s := 4928774200) (p := 23) (r := 3) (by decide) h2666 (fun _ => h2662)
  have h2668 := advance_search (n := 2636302383) (s := 4928774200) (p := 21) (r := 3) h2667
  have h2669 := power 138752757 246438710 19 2 4 (by decide +kernel)
  have h2670 := split_power (n := 138752757) (s := 246438710) (p := 19) (e := 1) (r := 4) h2668 h2669
  have h2671 := power 138752757 246438710 23 1 4 (by decide +kernel)
  have h2672 := scan 138752757 246438710 25 5 (by decide +kernel)
  have h2673 := split_prime (n := 138752757) (s := 246438710) (p := 23) (r := 4) (by decide) h2672 (fun _ => h2671)
  have h2674 := advance_search (n := 138752757) (s := 246438710) (p := 21) (r := 4) h2673
  have h2675 := split_prime (n := 138752757) (s := 246438710) (p := 19) (r := 4) (by decide) h2674 (fun _ => h2670)
  have h2676 := split_prime (n := 138752757) (s := 246438710) (p := 17) (r := 4) (by decide) h2675 (fun _ => h2661)
  have h2677 := advance_search (n := 138752757) (s := 246438710) (p := 15) (r := 4) h2676
  have h2678 := power 10673289 17602765 13 2 5 (by decide +kernel)
  have h2679 := split_power (n := 10673289) (s := 17602765) (p := 13) (e := 1) (r := 5) h2677 h2678
  have h2680 := scan 10673289 17602765 15 6 (by decide +kernel)
  have h2681 := split_prime (n := 10673289) (s := 17602765) (p := 13) (r := 5) (by decide) h2680 (fun _ => h2679)
  have h2682 := power 729 1093 11 5 6 (by decide +kernel)
  have h2683 := split_power (n := 729) (s := 1093) (p := 11) (e := 4) (r := 6) h2681 h2682
  have h2684 := split_power (n := 729) (s := 1093) (p := 11) (e := 3) (r := 6) h2660 h2683
  have h2685 := split_power (n := 729) (s := 1093) (p := 11) (e := 2) (r := 6) h2624 h2684
  have h2686 := split_power (n := 729) (s := 1093) (p := 11) (e := 1) (r := 6) h2505 h2685
  have h2687 := scan 161109 275436 19 5 (by decide +kernel)
  have h2688 := scan 1196878761 2254902720 25 3 (by decide +kernel)
  have h2689 := power 52038207 93954280 23 2 3 (by decide +kernel)
  have h2690 := split_power (n := 52038207) (s := 93954280) (p := 23) (e := 1) (r := 3) h2688 h2689
  have h2691 := scan 52038207 93954280 25 4 (by decide +kernel)
  have h2692 := split_prime (n := 52038207) (s := 93954280) (p := 23) (r := 3) (by decide) h2691 (fun _ => h2690)
  have h2693 := advance_search (n := 52038207) (s := 93954280) (p := 21) (r := 3) h2692
  have h2694 := power 2738853 4697714 19 2 4 (by decide +kernel)
  have h2695 := split_power (n := 2738853) (s := 4697714) (p := 19) (e := 1) (r := 4) h2693 h2694
  have h2696 := scan 2738853 4697714 21 5 (by decide +kernel)
  have h2697 := split_prime (n := 2738853) (s := 4697714) (p := 19) (r := 4) (by decide) h2696 (fun _ => h2695)
  have h2698 := power 9477 15302 17 3 5 (by decide +kernel)
  have h2699 := split_power (n := 9477) (s := 15302) (p := 17) (e := 2) (r := 5) h2697 h2698
  have h2700 := split_power (n := 9477) (s := 15302) (p := 17) (e := 1) (r := 5) h2687 h2699
  have h2701 := scan 9477 15302 19 6 (by decide +kernel)
  have h2702 := split_prime (n := 9477) (s := 15302) (p := 17) (r := 5) (by decide) h2701 (fun _ => h2700)
  have h2703 := advance_search (n := 9477) (s := 15302) (p := 15) (r := 5) h2702
  have h2704 := power 729 1093 13 2 6 (by decide +kernel)
  have h2705 := split_power (n := 729) (s := 1093) (p := 13) (e := 1) (r := 6) h2703 h2704
  have h2706 := scan 729 1093 15 7 (by decide +kernel)
  have h2707 := split_prime (n := 729) (s := 1093) (p := 13) (r := 6) (by decide) h2706 (fun _ => h2705)
  have h2708 := split_prime (n := 729) (s := 1093) (p := 11) (r := 6) (by decide) h2707 (fun _ => h2686)
  have h2709 := advance_search (n := 729) (s := 1093) (p := 9) (r := 6) h2708
  have h2710 := split_prime (n := 729) (s := 1093) (p := 7) (r := 6) (by decide) h2709 (fun _ => h2226)
  exact h2710

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem length8 : (State.scan 729 1093 7 8).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := power 5103 8744 11 1 6 (by decide +kernel)
  have h2 := power 5103 8744 13 1 6 (by decide +kernel)
  have h3 := power 5103 8744 17 1 6 (by decide +kernel)
  have h4 := power 2230011 4197120 29 1 4 (by decide +kernel)
  have h5 := power 2230011 4197120 31 1 4 (by decide +kernel)
  have h6 := power 2230011 4197120 37 1 4 (by decide +kernel)
  have h7 := power 2230011 4197120 41 1 4 (by decide +kernel)
  have h8 := power 95890473 184673280 47 1 3 (by decide +kernel)
  have h9 := power 95890473 184673280 53 1 3 (by decide +kernel)
  have h10 := power 95890473 184673280 59 1 3 (by decide +kernel)
  have h11 := power 95890473 184673280 61 1 3 (by decide +kernel)
  have h12 := power 95890473 184673280 67 1 3 (by decide +kernel)
  have h13 := power 95890473 184673280 71 1 3 (by decide +kernel)
  have h14 := power 95890473 184673280 73 1 3 (by decide +kernel)
  have h15 := scan 95890473 184673280 75 4 (by decide +kernel)
  have h16 := split_prime (n := 95890473) (s := 184673280) (p := 73) (r := 3) (by decide) h15 (fun _ => h14)
  have h17 := split_prime (n := 95890473) (s := 184673280) (p := 71) (r := 3) (by decide) h16 (fun _ => h13)
  have h18 := advance_search (n := 95890473) (s := 184673280) (p := 69) (r := 3) h17
  have h19 := split_prime (n := 95890473) (s := 184673280) (p := 67) (r := 3) (by decide) h18 (fun _ => h12)
  have h20 := advance_search (n := 95890473) (s := 184673280) (p := 63) (r := 3) h19
  have h21 := split_prime (n := 95890473) (s := 184673280) (p := 61) (r := 3) (by decide) h20 (fun _ => h11)
  have h22 := split_prime (n := 95890473) (s := 184673280) (p := 59) (r := 3) (by decide) h21 (fun _ => h10)
  have h23 := advance_search (n := 95890473) (s := 184673280) (p := 55) (r := 3) h22
  have h24 := split_prime (n := 95890473) (s := 184673280) (p := 53) (r := 3) (by decide) h23 (fun _ => h9)
  have h25 := advance_search (n := 95890473) (s := 184673280) (p := 49) (r := 3) h24
  have h26 := split_prime (n := 95890473) (s := 184673280) (p := 47) (r := 3) (by decide) h25 (fun _ => h8)
  have h27 := advance_search (n := 95890473) (s := 184673280) (p := 45) (r := 3) h26
  have h28 := power 2230011 4197120 43 2 4 (by decide +kernel)
  have h29 := split_power (n := 2230011) (s := 4197120) (p := 43) (e := 1) (r := 4) h27 h28
  have h30 := power 104810517 201461760 53 1 3 (by decide +kernel)
  have h31 := power 104810517 201461760 59 1 3 (by decide +kernel)
  have h32 := power 104810517 201461760 61 1 3 (by decide +kernel)
  have h33 := scan 104810517 201461760 63 4 (by decide +kernel)
  have h34 := split_prime (n := 104810517) (s := 201461760) (p := 61) (r := 3) (by decide) h33 (fun _ => h32)
  have h35 := split_prime (n := 104810517) (s := 201461760) (p := 59) (r := 3) (by decide) h34 (fun _ => h31)
  have h36 := advance_search (n := 104810517) (s := 201461760) (p := 55) (r := 3) h35
  have h37 := split_prime (n := 104810517) (s := 201461760) (p := 53) (r := 3) (by decide) h36 (fun _ => h30)
  have h38 := advance_search (n := 104810517) (s := 201461760) (p := 49) (r := 3) h37
  have h39 := power 2230011 4197120 47 2 4 (by decide +kernel)
  have h40 := split_power (n := 2230011) (s := 4197120) (p := 47) (e := 1) (r := 4) h38 h39
  have h41 := power 2230011 4197120 53 1 4 (by decide +kernel)
  have h42 := power 131570649 251827200 61 1 3 (by decide +kernel)
  have h43 := scan 131570649 251827200 63 4 (by decide +kernel)
  have h44 := split_prime (n := 131570649) (s := 251827200) (p := 61) (r := 3) (by decide) h43 (fun _ => h42)
  have h45 := power 2230011 4197120 59 2 4 (by decide +kernel)
  have h46 := split_power (n := 2230011) (s := 4197120) (p := 59) (e := 1) (r := 4) h44 h45
  have h47 := power 136030671 260221440 67 1 3 (by decide +kernel)
  have h48 := scan 136030671 260221440 69 4 (by decide +kernel)
  have h49 := split_prime (n := 136030671) (s := 260221440) (p := 67) (r := 3) (by decide) h48 (fun _ => h47)
  have h50 := advance_search (n := 136030671) (s := 260221440) (p := 63) (r := 3) h49
  have h51 := power 2230011 4197120 61 2 4 (by decide +kernel)
  have h52 := split_power (n := 2230011) (s := 4197120) (p := 61) (e := 1) (r := 4) h50 h51
  have h53 := scan 2230011 4197120 63 5 (by decide +kernel)
  have h54 := split_prime (n := 2230011) (s := 4197120) (p := 61) (r := 4) (by decide) h53 (fun _ => h52)
  have h55 := split_prime (n := 2230011) (s := 4197120) (p := 59) (r := 4) (by decide) h54 (fun _ => h46)
  have h56 := advance_search (n := 2230011) (s := 4197120) (p := 55) (r := 4) h55
  have h57 := split_prime (n := 2230011) (s := 4197120) (p := 53) (r := 4) (by decide) h56 (fun _ => h41)
  have h58 := advance_search (n := 2230011) (s := 4197120) (p := 49) (r := 4) h57
  have h59 := split_prime (n := 2230011) (s := 4197120) (p := 47) (r := 4) (by decide) h58 (fun _ => h40)
  have h60 := advance_search (n := 2230011) (s := 4197120) (p := 45) (r := 4) h59
  have h61 := split_prime (n := 2230011) (s := 4197120) (p := 43) (r := 4) (by decide) h60 (fun _ => h29)
  have h62 := split_prime (n := 2230011) (s := 4197120) (p := 41) (r := 4) (by decide) h61 (fun _ => h7)
  have h63 := advance_search (n := 2230011) (s := 4197120) (p := 39) (r := 4) h62
  have h64 := split_prime (n := 2230011) (s := 4197120) (p := 37) (r := 4) (by decide) h63 (fun _ => h6)
  have h65 := advance_search (n := 2230011) (s := 4197120) (p := 33) (r := 4) h64
  have h66 := split_prime (n := 2230011) (s := 4197120) (p := 31) (r := 4) (by decide) h65 (fun _ => h5)
  have h67 := split_prime (n := 2230011) (s := 4197120) (p := 29) (r := 4) (by decide) h66 (fun _ => h4)
  have h68 := advance_search (n := 2230011) (s := 4197120) (p := 25) (r := 4) h67
  have h69 := power 96957 174880 23 2 5 (by decide +kernel)
  have h70 := split_power (n := 96957) (s := 174880) (p := 23) (e := 1) (r := 5) h68 h69
  have h71 := power 87164343 167884800 37 1 3 (by decide +kernel)
  have h72 := power 87164343 167884800 41 1 3 (by decide +kernel)
  have h73 := power 87164343 167884800 43 1 3 (by decide +kernel)
  have h74 := power 87164343 167884800 47 1 3 (by decide +kernel)
  have h75 := power 87164343 167884800 53 1 3 (by decide +kernel)
  have h76 := power 87164343 167884800 59 1 3 (by decide +kernel)
  have h77 := power 87164343 167884800 61 1 3 (by decide +kernel)
  have h78 := power 87164343 167884800 67 1 3 (by decide +kernel)
  have h79 := power 87164343 167884800 71 1 3 (by decide +kernel)
  have h80 := power 87164343 167884800 73 1 3 (by decide +kernel)
  have h81 := scan 87164343 167884800 75 4 (by decide +kernel)
  have h82 := split_prime (n := 87164343) (s := 167884800) (p := 73) (r := 3) (by decide) h81 (fun _ => h80)
  have h83 := split_prime (n := 87164343) (s := 167884800) (p := 71) (r := 3) (by decide) h82 (fun _ => h79)
  have h84 := advance_search (n := 87164343) (s := 167884800) (p := 69) (r := 3) h83
  have h85 := split_prime (n := 87164343) (s := 167884800) (p := 67) (r := 3) (by decide) h84 (fun _ => h78)
  have h86 := advance_search (n := 87164343) (s := 167884800) (p := 63) (r := 3) h85
  have h87 := split_prime (n := 87164343) (s := 167884800) (p := 61) (r := 3) (by decide) h86 (fun _ => h77)
  have h88 := split_prime (n := 87164343) (s := 167884800) (p := 59) (r := 3) (by decide) h87 (fun _ => h76)
  have h89 := advance_search (n := 87164343) (s := 167884800) (p := 55) (r := 3) h88
  have h90 := split_prime (n := 87164343) (s := 167884800) (p := 53) (r := 3) (by decide) h89 (fun _ => h75)
  have h91 := advance_search (n := 87164343) (s := 167884800) (p := 49) (r := 3) h90
  have h92 := split_prime (n := 87164343) (s := 167884800) (p := 47) (r := 3) (by decide) h91 (fun _ => h74)
  have h93 := advance_search (n := 87164343) (s := 167884800) (p := 45) (r := 3) h92
  have h94 := split_prime (n := 87164343) (s := 167884800) (p := 43) (r := 3) (by decide) h93 (fun _ => h73)
  have h95 := split_prime (n := 87164343) (s := 167884800) (p := 41) (r := 3) (by decide) h94 (fun _ => h72)
  have h96 := advance_search (n := 87164343) (s := 167884800) (p := 39) (r := 3) h95
  have h97 := split_prime (n := 87164343) (s := 167884800) (p := 37) (r := 3) (by decide) h96 (fun _ => h71)
  have h98 := advance_search (n := 87164343) (s := 167884800) (p := 33) (r := 3) h97
  have h99 := power 2811753 5246400 31 2 4 (by decide +kernel)
  have h100 := split_power (n := 2811753) (s := 5246400) (p := 31) (e := 1) (r := 4) h98 h99
  have h101 := power 2811753 5246400 37 1 4 (by decide +kernel)
  have h102 := power 2811753 5246400 41 1 4 (by decide +kernel)
  have h103 := power 120905379 230841600 47 1 3 (by decide +kernel)
  have h104 := power 120905379 230841600 53 1 3 (by decide +kernel)
  have h105 := power 120905379 230841600 59 1 3 (by decide +kernel)
  have h106 := power 7375228119 14312179200 67 1 2 (by decide +kernel)
  have h107 := scan 7375228119 14312179200 69 3 (by decide +kernel)
  have h108 := split_prime (n := 7375228119) (s := 14312179200) (p := 67) (r := 2) (by decide) h107 (fun _ => h106)
  have h109 := advance_search (n := 7375228119) (s := 14312179200) (p := 63) (r := 2) h108
  have h110 := power 120905379 230841600 61 2 3 (by decide +kernel)
  have h111 := split_power (n := 120905379) (s := 230841600) (p := 61) (e := 1) (r := 3) h109 h110
  have h112 := scan 120905379 230841600 63 4 (by decide +kernel)
  have h113 := split_prime (n := 120905379) (s := 230841600) (p := 61) (r := 3) (by decide) h112 (fun _ => h111)
  have h114 := split_prime (n := 120905379) (s := 230841600) (p := 59) (r := 3) (by decide) h113 (fun _ => h105)
  have h115 := advance_search (n := 120905379) (s := 230841600) (p := 55) (r := 3) h114
  have h116 := split_prime (n := 120905379) (s := 230841600) (p := 53) (r := 3) (by decide) h115 (fun _ => h104)
  have h117 := advance_search (n := 120905379) (s := 230841600) (p := 49) (r := 3) h116
  have h118 := split_prime (n := 120905379) (s := 230841600) (p := 47) (r := 3) (by decide) h117 (fun _ => h103)
  have h119 := advance_search (n := 120905379) (s := 230841600) (p := 45) (r := 3) h118
  have h120 := power 2811753 5246400 43 2 4 (by decide +kernel)
  have h121 := split_power (n := 2811753) (s := 5246400) (p := 43) (e := 1) (r := 4) h119 h120
  have h122 := power 2811753 5246400 47 1 4 (by decide +kernel)
  have h123 := scan 2811753 5246400 49 5 (by decide +kernel)
  have h124 := split_prime (n := 2811753) (s := 5246400) (p := 47) (r := 4) (by decide) h123 (fun _ => h122)
  have h125 := advance_search (n := 2811753) (s := 5246400) (p := 45) (r := 4) h124
  have h126 := split_prime (n := 2811753) (s := 5246400) (p := 43) (r := 4) (by decide) h125 (fun _ => h121)
  have h127 := split_prime (n := 2811753) (s := 5246400) (p := 41) (r := 4) (by decide) h126 (fun _ => h102)
  have h128 := advance_search (n := 2811753) (s := 5246400) (p := 39) (r := 4) h127
  have h129 := split_prime (n := 2811753) (s := 5246400) (p := 37) (r := 4) (by decide) h128 (fun _ => h101)
  have h130 := advance_search (n := 2811753) (s := 5246400) (p := 33) (r := 4) h129
  have h131 := split_prime (n := 2811753) (s := 5246400) (p := 31) (r := 4) (by decide) h130 (fun _ => h100)
  have h132 := power 96957 174880 29 2 5 (by decide +kernel)
  have h133 := split_power (n := 96957) (s := 174880) (p := 29) (e := 1) (r := 5) h131 h132
  have h134 := power 3005667 5596160 37 1 4 (by decide +kernel)
  have h135 := power 3005667 5596160 41 1 4 (by decide +kernel)
  have h136 := power 6074453007 11819089920 53 1 2 (by decide +kernel)
  have h137 := power 6074453007 11819089920 59 1 2 (by decide +kernel)
  have h138 := power 6074453007 11819089920 61 1 2 (by decide +kernel)
  have h139 := power 6074453007 11819089920 67 1 2 (by decide +kernel)
  have h140 := power 6074453007 11819089920 71 1 2 (by decide +kernel)
  have h141 := power 6074453007 11819089920 73 1 2 (by decide +kernel)
  have h142 := scan 6074453007 11819089920 75 3 (by decide +kernel)
  have h143 := split_prime (n := 6074453007) (s := 11819089920) (p := 73) (r := 2) (by decide) h142 (fun _ => h141)
  have h144 := split_prime (n := 6074453007) (s := 11819089920) (p := 71) (r := 2) (by decide) h143 (fun _ => h140)
  have h145 := advance_search (n := 6074453007) (s := 11819089920) (p := 69) (r := 2) h144
  have h146 := split_prime (n := 6074453007) (s := 11819089920) (p := 67) (r := 2) (by decide) h145 (fun _ => h139)
  have h147 := advance_search (n := 6074453007) (s := 11819089920) (p := 63) (r := 2) h146
  have h148 := split_prime (n := 6074453007) (s := 11819089920) (p := 61) (r := 2) (by decide) h147 (fun _ => h138)
  have h149 := split_prime (n := 6074453007) (s := 11819089920) (p := 59) (r := 2) (by decide) h148 (fun _ => h137)
  have h150 := advance_search (n := 6074453007) (s := 11819089920) (p := 55) (r := 2) h149
  have h151 := split_prime (n := 6074453007) (s := 11819089920) (p := 53) (r := 2) (by decide) h150 (fun _ => h136)
  have h152 := advance_search (n := 6074453007) (s := 11819089920) (p := 49) (r := 2) h151
  have h153 := power 129243681 246231040 47 2 3 (by decide +kernel)
  have h154 := split_power (n := 129243681) (s := 246231040) (p := 47) (e := 1) (r := 3) h152 h153
  have h155 := power 129243681 246231040 53 1 3 (by decide +kernel)
  have h156 := power 129243681 246231040 59 1 3 (by decide +kernel)
  have h157 := power 129243681 246231040 61 1 3 (by decide +kernel)
  have h158 := power 129243681 246231040 67 1 3 (by decide +kernel)
  have h159 := scan 129243681 246231040 69 4 (by decide +kernel)
  have h160 := split_prime (n := 129243681) (s := 246231040) (p := 67) (r := 3) (by decide) h159 (fun _ => h158)
  have h161 := advance_search (n := 129243681) (s := 246231040) (p := 63) (r := 3) h160
  have h162 := split_prime (n := 129243681) (s := 246231040) (p := 61) (r := 3) (by decide) h161 (fun _ => h157)
  have h163 := split_prime (n := 129243681) (s := 246231040) (p := 59) (r := 3) (by decide) h162 (fun _ => h156)
  have h164 := advance_search (n := 129243681) (s := 246231040) (p := 55) (r := 3) h163
  have h165 := split_prime (n := 129243681) (s := 246231040) (p := 53) (r := 3) (by decide) h164 (fun _ => h155)
  have h166 := advance_search (n := 129243681) (s := 246231040) (p := 49) (r := 3) h165
  have h167 := split_prime (n := 129243681) (s := 246231040) (p := 47) (r := 3) (by decide) h166 (fun _ => h154)
  have h168 := advance_search (n := 129243681) (s := 246231040) (p := 45) (r := 3) h167
  have h169 := power 3005667 5596160 43 2 4 (by decide +kernel)
  have h170 := split_power (n := 3005667) (s := 5596160) (p := 43) (e := 1) (r := 4) h168 h169
  have h171 := power 3005667 5596160 47 1 4 (by decide +kernel)
  have h172 := scan 3005667 5596160 49 5 (by decide +kernel)
  have h173 := split_prime (n := 3005667) (s := 5596160) (p := 47) (r := 4) (by decide) h172 (fun _ => h171)
  have h174 := advance_search (n := 3005667) (s := 5596160) (p := 45) (r := 4) h173
  have h175 := split_prime (n := 3005667) (s := 5596160) (p := 43) (r := 4) (by decide) h174 (fun _ => h170)
  have h176 := split_prime (n := 3005667) (s := 5596160) (p := 41) (r := 4) (by decide) h175 (fun _ => h135)
  have h177 := advance_search (n := 3005667) (s := 5596160) (p := 39) (r := 4) h176
  have h178 := split_prime (n := 3005667) (s := 5596160) (p := 37) (r := 4) (by decide) h177 (fun _ => h134)
  have h179 := advance_search (n := 3005667) (s := 5596160) (p := 33) (r := 4) h178
  have h180 := power 96957 174880 31 2 5 (by decide +kernel)
  have h181 := split_power (n := 96957) (s := 174880) (p := 31) (e := 1) (r := 5) h179 h180
  have h182 := scan 96957 174880 33 6 (by decide +kernel)
  have h183 := split_prime (n := 96957) (s := 174880) (p := 31) (r := 5) (by decide) h182 (fun _ => h181)
  have h184 := split_prime (n := 96957) (s := 174880) (p := 29) (r := 5) (by decide) h183 (fun _ => h133)
  have h185 := advance_search (n := 96957) (s := 174880) (p := 25) (r := 5) h184
  have h186 := split_prime (n := 96957) (s := 174880) (p := 23) (r := 5) (by decide) h185 (fun _ => h70)
  have h187 := advance_search (n := 96957) (s := 174880) (p := 21) (r := 5) h186
  have h188 := power 5103 8744 19 2 6 (by decide +kernel)
  have h189 := split_power (n := 5103) (s := 8744) (p := 19) (e := 1) (r := 6) h187 h188
  have h190 := power 105514731 201461760 37 1 3 (by decide +kernel)
  have h191 := power 105514731 201461760 41 1 3 (by decide +kernel)
  have h192 := power 105514731 201461760 43 1 3 (by decide +kernel)
  have h193 := scan 105514731 201461760 45 4 (by decide +kernel)
  have h194 := split_prime (n := 105514731) (s := 201461760) (p := 43) (r := 3) (by decide) h193 (fun _ => h192)
  have h195 := split_prime (n := 105514731) (s := 201461760) (p := 41) (r := 3) (by decide) h194 (fun _ => h191)
  have h196 := advance_search (n := 105514731) (s := 201461760) (p := 39) (r := 3) h195
  have h197 := split_prime (n := 105514731) (s := 201461760) (p := 37) (r := 3) (by decide) h196 (fun _ => h190)
  have h198 := advance_search (n := 105514731) (s := 201461760) (p := 33) (r := 3) h197
  have h199 := power 3403701 6295680 31 2 4 (by decide +kernel)
  have h200 := split_power (n := 3403701) (s := 6295680) (p := 31) (e := 1) (r := 4) h198 h199
  have h201 := power 125936937 239235840 41 1 3 (by decide +kernel)
  have h202 := power 125936937 239235840 43 1 3 (by decide +kernel)
  have h203 := scan 125936937 239235840 45 4 (by decide +kernel)
  have h204 := split_prime (n := 125936937) (s := 239235840) (p := 43) (r := 3) (by decide) h203 (fun _ => h202)
  have h205 := split_prime (n := 125936937) (s := 239235840) (p := 41) (r := 3) (by decide) h204 (fun _ => h201)
  have h206 := advance_search (n := 125936937) (s := 239235840) (p := 39) (r := 3) h205
  have h207 := power 3403701 6295680 37 2 4 (by decide +kernel)
  have h208 := split_power (n := 3403701) (s := 6295680) (p := 37) (e := 1) (r := 4) h206 h207
  have h209 := scan 3403701 6295680 39 5 (by decide +kernel)
  have h210 := split_prime (n := 3403701) (s := 6295680) (p := 37) (r := 4) (by decide) h209 (fun _ => h208)
  have h211 := advance_search (n := 3403701) (s := 6295680) (p := 33) (r := 4) h210
  have h212 := split_prime (n := 3403701) (s := 6295680) (p := 31) (r := 4) (by decide) h211 (fun _ => h200)
  have h213 := power 117369 209856 29 2 5 (by decide +kernel)
  have h214 := split_power (n := 117369) (s := 209856) (p := 29) (e := 1) (r := 5) h212 h213
  have h215 := power 134622243 255184896 41 1 3 (by decide +kernel)
  have h216 := power 5788756449 11228135424 47 1 2 (by decide +kernel)
  have h217 := power 5788756449 11228135424 53 1 2 (by decide +kernel)
  have h218 := power 5788756449 11228135424 59 1 2 (by decide +kernel)
  have h219 := scan 5788756449 11228135424 61 3 (by decide +kernel)
  have h220 := split_prime (n := 5788756449) (s := 11228135424) (p := 59) (r := 2) (by decide) h219 (fun _ => h218)
  have h221 := advance_search (n := 5788756449) (s := 11228135424) (p := 55) (r := 2) h220
  have h222 := split_prime (n := 5788756449) (s := 11228135424) (p := 53) (r := 2) (by decide) h221 (fun _ => h217)
  have h223 := advance_search (n := 5788756449) (s := 11228135424) (p := 49) (r := 2) h222
  have h224 := split_prime (n := 5788756449) (s := 11228135424) (p := 47) (r := 2) (by decide) h223 (fun _ => h216)
  have h225 := advance_search (n := 5788756449) (s := 11228135424) (p := 45) (r := 2) h224
  have h226 := power 134622243 255184896 43 2 3 (by decide +kernel)
  have h227 := split_power (n := 134622243) (s := 255184896) (p := 43) (e := 1) (r := 3) h225 h226
  have h228 := scan 134622243 255184896 45 4 (by decide +kernel)
  have h229 := split_prime (n := 134622243) (s := 255184896) (p := 43) (r := 3) (by decide) h228 (fun _ => h227)
  have h230 := split_prime (n := 134622243) (s := 255184896) (p := 41) (r := 3) (by decide) h229 (fun _ => h215)
  have h231 := advance_search (n := 134622243) (s := 255184896) (p := 39) (r := 3) h230
  have h232 := power 3638439 6715392 37 2 4 (by decide +kernel)
  have h233 := split_power (n := 3638439) (s := 6715392) (p := 37) (e := 1) (r := 4) h231 h232
  have h234 := scan 3638439 6715392 39 5 (by decide +kernel)
  have h235 := split_prime (n := 3638439) (s := 6715392) (p := 37) (r := 4) (by decide) h234 (fun _ => h233)
  have h236 := advance_search (n := 3638439) (s := 6715392) (p := 33) (r := 4) h235
  have h237 := power 117369 209856 31 2 5 (by decide +kernel)
  have h238 := split_power (n := 117369) (s := 209856) (p := 31) (e := 1) (r := 5) h236 h237
  have h239 := scan 117369 209856 33 6 (by decide +kernel)
  have h240 := split_prime (n := 117369) (s := 209856) (p := 31) (r := 5) (by decide) h239 (fun _ => h238)
  have h241 := split_prime (n := 117369) (s := 209856) (p := 29) (r := 5) (by decide) h240 (fun _ => h214)
  have h242 := advance_search (n := 117369) (s := 209856) (p := 25) (r := 5) h241
  have h243 := power 5103 8744 23 2 6 (by decide +kernel)
  have h244 := split_power (n := 5103) (s := 8744) (p := 23) (e := 1) (r := 6) h242 h243
  have h245 := power 147987 262320 31 1 5 (by decide +kernel)
  have h246 := scan 147987 262320 33 6 (by decide +kernel)
  have h247 := split_prime (n := 147987) (s := 262320) (p := 31) (r := 5) (by decide) h246 (fun _ => h245)
  have h248 := power 5103 8744 29 2 6 (by decide +kernel)
  have h249 := split_power (n := 5103) (s := 8744) (p := 29) (e := 1) (r := 6) h247 h248
  have h250 := scan 5103 8744 31 7 (by decide +kernel)
  have h251 := split_prime (n := 5103) (s := 8744) (p := 29) (r := 6) (by decide) h250 (fun _ => h249)
  have h252 := advance_search (n := 5103) (s := 8744) (p := 25) (r := 6) h251
  have h253 := split_prime (n := 5103) (s := 8744) (p := 23) (r := 6) (by decide) h252 (fun _ => h244)
  have h254 := advance_search (n := 5103) (s := 8744) (p := 21) (r := 6) h253
  have h255 := split_prime (n := 5103) (s := 8744) (p := 19) (r := 6) (by decide) h254 (fun _ => h189)
  have h256 := split_prime (n := 5103) (s := 8744) (p := 17) (r := 6) (by decide) h255 (fun _ => h3)
  have h257 := advance_search (n := 5103) (s := 8744) (p := 15) (r := 6) h256
  have h258 := split_prime (n := 5103) (s := 8744) (p := 13) (r := 6) (by decide) h257 (fun _ => h2)
  have h259 := split_prime (n := 5103) (s := 8744) (p := 11) (r := 6) (by decide) h258 (fun _ => h1)
  have h260 := advance_search (n := 5103) (s := 8744) (p := 9) (r := 6) h259
  have h261 := power 35721 62301 11 1 6 (by decide +kernel)
  have h262 := power 35721 62301 13 1 6 (by decide +kernel)
  have h263 := scan 35721 62301 15 7 (by decide +kernel)
  have h264 := split_prime (n := 35721) (s := 62301) (p := 13) (r := 6) (by decide) h263 (fun _ => h262)
  have h265 := split_prime (n := 35721) (s := 62301) (p := 11) (r := 6) (by decide) h264 (fun _ => h261)
  have h266 := advance_search (n := 35721) (s := 62301) (p := 9) (r := 6) h265
  have h267 := power 729 1093 7 3 7 (by decide +kernel)
  have h268 := split_power (n := 729) (s := 1093) (p := 7) (e := 2) (r := 7) h266 h267
  have h269 := split_power (n := 729) (s := 1093) (p := 7) (e := 1) (r := 7) h260 h268
  have h270 := power 104247 183624 17 1 5 (by decide +kernel)
  have h271 := power 45555939 88139520 31 1 3 (by decide +kernel)
  have h272 := power 45555939 88139520 37 1 3 (by decide +kernel)
  have h273 := power 45555939 88139520 41 1 3 (by decide +kernel)
  have h274 := power 45555939 88139520 43 1 3 (by decide +kernel)
  have h275 := power 45555939 88139520 47 1 3 (by decide +kernel)
  have h276 := power 45555939 88139520 53 1 3 (by decide +kernel)
  have h277 := power 45555939 88139520 59 1 3 (by decide +kernel)
  have h278 := power 45555939 88139520 61 1 3 (by decide +kernel)
  have h279 := power 45555939 88139520 67 1 3 (by decide +kernel)
  have h280 := scan 45555939 88139520 69 4 (by decide +kernel)
  have h281 := split_prime (n := 45555939) (s := 88139520) (p := 67) (r := 3) (by decide) h280 (fun _ => h279)
  have h282 := advance_search (n := 45555939) (s := 88139520) (p := 63) (r := 3) h281
  have h283 := split_prime (n := 45555939) (s := 88139520) (p := 61) (r := 3) (by decide) h282 (fun _ => h278)
  have h284 := split_prime (n := 45555939) (s := 88139520) (p := 59) (r := 3) (by decide) h283 (fun _ => h277)
  have h285 := advance_search (n := 45555939) (s := 88139520) (p := 55) (r := 3) h284
  have h286 := split_prime (n := 45555939) (s := 88139520) (p := 53) (r := 3) (by decide) h285 (fun _ => h276)
  have h287 := advance_search (n := 45555939) (s := 88139520) (p := 49) (r := 3) h286
  have h288 := split_prime (n := 45555939) (s := 88139520) (p := 47) (r := 3) (by decide) h287 (fun _ => h275)
  have h289 := advance_search (n := 45555939) (s := 88139520) (p := 45) (r := 3) h288
  have h290 := split_prime (n := 45555939) (s := 88139520) (p := 43) (r := 3) (by decide) h289 (fun _ => h274)
  have h291 := split_prime (n := 45555939) (s := 88139520) (p := 41) (r := 3) (by decide) h290 (fun _ => h273)
  have h292 := advance_search (n := 45555939) (s := 88139520) (p := 39) (r := 3) h291
  have h293 := split_prime (n := 45555939) (s := 88139520) (p := 37) (r := 3) (by decide) h292 (fun _ => h272)
  have h294 := advance_search (n := 45555939) (s := 88139520) (p := 33) (r := 3) h293
  have h295 := split_prime (n := 45555939) (s := 88139520) (p := 31) (r := 3) (by decide) h294 (fun _ => h271)
  have h296 := split_jump (n := 45555939) (s := 88139520) (p := 25) (B := 29) (r := 3) (by decide) (by decide) h295
  have h297 := power 1980693 3672480 23 2 4 (by decide +kernel)
  have h298 := split_power (n := 1980693) (s := 3672480) (p := 23) (e := 1) (r := 4) h296 h297
  have h299 := power 57440097 110174400 31 1 3 (by decide +kernel)
  have h300 := power 57440097 110174400 37 1 3 (by decide +kernel)
  have h301 := power 57440097 110174400 41 1 3 (by decide +kernel)
  have h302 := power 57440097 110174400 43 1 3 (by decide +kernel)
  have h303 := power 57440097 110174400 47 1 3 (by decide +kernel)
  have h304 := power 57440097 110174400 53 1 3 (by decide +kernel)
  have h305 := power 57440097 110174400 59 1 3 (by decide +kernel)
  have h306 := power 3503845917 6830812800 67 1 2 (by decide +kernel)
  have h307 := scan 3503845917 6830812800 69 3 (by decide +kernel)
  have h308 := split_prime (n := 3503845917) (s := 6830812800) (p := 67) (r := 2) (by decide) h307 (fun _ => h306)
  have h309 := advance_search (n := 3503845917) (s := 6830812800) (p := 63) (r := 2) h308
  have h310 := power 57440097 110174400 61 2 3 (by decide +kernel)
  have h311 := split_power (n := 57440097) (s := 110174400) (p := 61) (e := 1) (r := 3) h309 h310
  have h312 := power 57440097 110174400 67 1 3 (by decide +kernel)
  have h313 := scan 57440097 110174400 69 4 (by decide +kernel)
  have h314 := split_prime (n := 57440097) (s := 110174400) (p := 67) (r := 3) (by decide) h313 (fun _ => h312)
  have h315 := advance_search (n := 57440097) (s := 110174400) (p := 63) (r := 3) h314
  have h316 := split_prime (n := 57440097) (s := 110174400) (p := 61) (r := 3) (by decide) h315 (fun _ => h311)
  have h317 := split_prime (n := 57440097) (s := 110174400) (p := 59) (r := 3) (by decide) h316 (fun _ => h305)
  have h318 := advance_search (n := 57440097) (s := 110174400) (p := 55) (r := 3) h317
  have h319 := split_prime (n := 57440097) (s := 110174400) (p := 53) (r := 3) (by decide) h318 (fun _ => h304)
  have h320 := advance_search (n := 57440097) (s := 110174400) (p := 49) (r := 3) h319
  have h321 := split_prime (n := 57440097) (s := 110174400) (p := 47) (r := 3) (by decide) h320 (fun _ => h303)
  have h322 := advance_search (n := 57440097) (s := 110174400) (p := 45) (r := 3) h321
  have h323 := split_prime (n := 57440097) (s := 110174400) (p := 43) (r := 3) (by decide) h322 (fun _ => h302)
  have h324 := split_prime (n := 57440097) (s := 110174400) (p := 41) (r := 3) (by decide) h323 (fun _ => h301)
  have h325 := advance_search (n := 57440097) (s := 110174400) (p := 39) (r := 3) h324
  have h326 := split_prime (n := 57440097) (s := 110174400) (p := 37) (r := 3) (by decide) h325 (fun _ => h300)
  have h327 := advance_search (n := 57440097) (s := 110174400) (p := 33) (r := 3) h326
  have h328 := split_prime (n := 57440097) (s := 110174400) (p := 31) (r := 3) (by decide) h327 (fun _ => h299)
  have h329 := power 1980693 3672480 29 2 4 (by decide +kernel)
  have h330 := split_power (n := 1980693) (s := 3672480) (p := 29) (e := 1) (r := 4) h328 h329
  have h331 := power 61401483 117519360 37 1 3 (by decide +kernel)
  have h332 := power 61401483 117519360 41 1 3 (by decide +kernel)
  have h333 := power 61401483 117519360 43 1 3 (by decide +kernel)
  have h334 := power 61401483 117519360 47 1 3 (by decide +kernel)
  have h335 := power 61401483 117519360 53 1 3 (by decide +kernel)
  have h336 := power 3622687497 7051161600 61 1 2 (by decide +kernel)
  have h337 := power 3622687497 7051161600 67 1 2 (by decide +kernel)
  have h338 := scan 3622687497 7051161600 69 3 (by decide +kernel)
  have h339 := split_prime (n := 3622687497) (s := 7051161600) (p := 67) (r := 2) (by decide) h338 (fun _ => h337)
  have h340 := advance_search (n := 3622687497) (s := 7051161600) (p := 63) (r := 2) h339
  have h341 := split_prime (n := 3622687497) (s := 7051161600) (p := 61) (r := 2) (by decide) h340 (fun _ => h336)
  have h342 := power 61401483 117519360 59 2 3 (by decide +kernel)
  have h343 := split_power (n := 61401483) (s := 117519360) (p := 59) (e := 1) (r := 3) h341 h342
  have h344 := power 61401483 117519360 61 1 3 (by decide +kernel)
  have h345 := power 4113899361 7991316480 71 1 2 (by decide +kernel)
  have h346 := power 4113899361 7991316480 73 1 2 (by decide +kernel)
  have h347 := scan 4113899361 7991316480 75 3 (by decide +kernel)
  have h348 := split_prime (n := 4113899361) (s := 7991316480) (p := 73) (r := 2) (by decide) h347 (fun _ => h346)
  have h349 := split_prime (n := 4113899361) (s := 7991316480) (p := 71) (r := 2) (by decide) h348 (fun _ => h345)
  have h350 := advance_search (n := 4113899361) (s := 7991316480) (p := 69) (r := 2) h349
  have h351 := power 61401483 117519360 67 2 3 (by decide +kernel)
  have h352 := split_power (n := 61401483) (s := 117519360) (p := 67) (e := 1) (r := 3) h350 h351
  have h353 := scan 61401483 117519360 69 4 (by decide +kernel)
  have h354 := split_prime (n := 61401483) (s := 117519360) (p := 67) (r := 3) (by decide) h353 (fun _ => h352)
  have h355 := advance_search (n := 61401483) (s := 117519360) (p := 63) (r := 3) h354
  have h356 := split_prime (n := 61401483) (s := 117519360) (p := 61) (r := 3) (by decide) h355 (fun _ => h344)
  have h357 := split_prime (n := 61401483) (s := 117519360) (p := 59) (r := 3) (by decide) h356 (fun _ => h343)
  have h358 := advance_search (n := 61401483) (s := 117519360) (p := 55) (r := 3) h357
  have h359 := split_prime (n := 61401483) (s := 117519360) (p := 53) (r := 3) (by decide) h358 (fun _ => h335)
  have h360 := advance_search (n := 61401483) (s := 117519360) (p := 49) (r := 3) h359
  have h361 := split_prime (n := 61401483) (s := 117519360) (p := 47) (r := 3) (by decide) h360 (fun _ => h334)
  have h362 := advance_search (n := 61401483) (s := 117519360) (p := 45) (r := 3) h361
  have h363 := split_prime (n := 61401483) (s := 117519360) (p := 43) (r := 3) (by decide) h362 (fun _ => h333)
  have h364 := split_prime (n := 61401483) (s := 117519360) (p := 41) (r := 3) (by decide) h363 (fun _ => h332)
  have h365 := advance_search (n := 61401483) (s := 117519360) (p := 39) (r := 3) h364
  have h366 := split_prime (n := 61401483) (s := 117519360) (p := 37) (r := 3) (by decide) h365 (fun _ => h331)
  have h367 := advance_search (n := 61401483) (s := 117519360) (p := 33) (r := 3) h366
  have h368 := power 1980693 3672480 31 2 4 (by decide +kernel)
  have h369 := split_power (n := 1980693) (s := 3672480) (p := 31) (e := 1) (r := 4) h367 h368
  have h370 := power 1980693 3672480 37 1 4 (by decide +kernel)
  have h371 := power 1980693 3672480 41 1 4 (by decide +kernel)
  have h372 := scan 1980693 3672480 43 5 (by decide +kernel)
  have h373 := split_prime (n := 1980693) (s := 3672480) (p := 41) (r := 4) (by decide) h372 (fun _ => h371)
  have h374 := advance_search (n := 1980693) (s := 3672480) (p := 39) (r := 4) h373
  have h375 := split_prime (n := 1980693) (s := 3672480) (p := 37) (r := 4) (by decide) h374 (fun _ => h370)
  have h376 := advance_search (n := 1980693) (s := 3672480) (p := 33) (r := 4) h375
  have h377 := split_prime (n := 1980693) (s := 3672480) (p := 31) (r := 4) (by decide) h376 (fun _ => h369)
  have h378 := split_prime (n := 1980693) (s := 3672480) (p := 29) (r := 4) (by decide) h377 (fun _ => h330)
  have h379 := advance_search (n := 1980693) (s := 3672480) (p := 25) (r := 4) h378
  have h380 := split_prime (n := 1980693) (s := 3672480) (p := 23) (r := 4) (by decide) h379 (fun _ => h298)
  have h381 := advance_search (n := 1980693) (s := 3672480) (p := 21) (r := 4) h380
  have h382 := power 104247 183624 19 2 5 (by decide +kernel)
  have h383 := split_power (n := 104247) (s := 183624) (p := 19) (e := 1) (r := 5) h381 h382
  have h384 := power 2397681 4406976 29 1 4 (by decide +kernel)
  have h385 := power 2750140107 5358882816 41 1 2 (by decide +kernel)
  have h386 := scan 2750140107 5358882816 43 3 (by decide +kernel)
  have h387 := split_prime (n := 2750140107) (s := 5358882816) (p := 41) (r := 2) (by decide) h386 (fun _ => h385)
  have h388 := advance_search (n := 2750140107) (s := 5358882816) (p := 39) (r := 2) h387
  have h389 := power 74328111 141023232 37 2 3 (by decide +kernel)
  have h390 := split_power (n := 74328111) (s := 141023232) (p := 37) (e := 1) (r := 3) h388 h389
  have h391 := scan 74328111 141023232 39 4 (by decide +kernel)
  have h392 := split_prime (n := 74328111) (s := 141023232) (p := 37) (r := 3) (by decide) h391 (fun _ => h390)
  have h393 := advance_search (n := 74328111) (s := 141023232) (p := 33) (r := 3) h392
  have h394 := power 2397681 4406976 31 2 4 (by decide +kernel)
  have h395 := split_power (n := 2397681) (s := 4406976) (p := 31) (e := 1) (r := 4) h393 h394
  have h396 := scan 2397681 4406976 33 5 (by decide +kernel)
  have h397 := split_prime (n := 2397681) (s := 4406976) (p := 31) (r := 4) (by decide) h396 (fun _ => h395)
  have h398 := split_prime (n := 2397681) (s := 4406976) (p := 29) (r := 4) (by decide) h397 (fun _ => h384)
  have h399 := advance_search (n := 2397681) (s := 4406976) (p := 25) (r := 4) h398
  have h400 := power 104247 183624 23 2 5 (by decide +kernel)
  have h401 := split_power (n := 104247) (s := 183624) (p := 23) (e := 1) (r := 5) h399 h400
  have h402 := power 104247 183624 29 1 5 (by decide +kernel)
  have h403 := scan 104247 183624 31 6 (by decide +kernel)
  have h404 := split_prime (n := 104247) (s := 183624) (p := 29) (r := 5) (by decide) h403 (fun _ => h402)
  have h405 := advance_search (n := 104247) (s := 183624) (p := 25) (r := 5) h404
  have h406 := split_prime (n := 104247) (s := 183624) (p := 23) (r := 5) (by decide) h405 (fun _ => h401)
  have h407 := advance_search (n := 104247) (s := 183624) (p := 21) (r := 5) h406
  have h408 := split_prime (n := 104247) (s := 183624) (p := 19) (r := 5) (by decide) h407 (fun _ => h383)
  have h409 := split_prime (n := 104247) (s := 183624) (p := 17) (r := 5) (by decide) h408 (fun _ => h270)
  have h410 := advance_search (n := 104247) (s := 183624) (p := 15) (r := 5) h409
  have h411 := power 8019 13116 13 2 6 (by decide +kernel)
  have h412 := split_power (n := 8019) (s := 13116) (p := 13) (e := 1) (r := 6) h410 h411
  have h413 := scan 8019 13116 15 7 (by decide +kernel)
  have h414 := split_prime (n := 8019) (s := 13116) (p := 13) (r := 6) (by decide) h413 (fun _ => h412)
  have h415 := power 1146717 2035166 17 1 5 (by decide +kernel)
  have h416 := power 1146717 2035166 19 1 5 (by decide +kernel)
  have h417 := power 26374491 48843984 29 1 4 (by decide +kernel)
  have h418 := power 26374491 48843984 31 1 4 (by decide +kernel)
  have h419 := power 26374491 48843984 37 1 4 (by decide +kernel)
  have h420 := scan 26374491 48843984 39 5 (by decide +kernel)
  have h421 := split_prime (n := 26374491) (s := 48843984) (p := 37) (r := 4) (by decide) h420 (fun _ => h419)
  have h422 := advance_search (n := 26374491) (s := 48843984) (p := 33) (r := 4) h421
  have h423 := split_prime (n := 26374491) (s := 48843984) (p := 31) (r := 4) (by decide) h422 (fun _ => h418)
  have h424 := split_prime (n := 26374491) (s := 48843984) (p := 29) (r := 4) (by decide) h423 (fun _ => h417)
  have h425 := advance_search (n := 26374491) (s := 48843984) (p := 25) (r := 4) h424
  have h426 := power 1146717 2035166 23 2 5 (by decide +kernel)
  have h427 := split_power (n := 1146717) (s := 2035166) (p := 23) (e := 1) (r := 5) h425 h426
  have h428 := power 33254793 61054980 31 1 4 (by decide +kernel)
  have h429 := scan 33254793 61054980 33 5 (by decide +kernel)
  have h430 := split_prime (n := 33254793) (s := 61054980) (p := 31) (r := 4) (by decide) h429 (fun _ => h428)
  have h431 := power 1146717 2035166 29 2 5 (by decide +kernel)
  have h432 := split_power (n := 1146717) (s := 2035166) (p := 29) (e := 1) (r := 5) h430 h431
  have h433 := power 1146717 2035166 31 1 5 (by decide +kernel)
  have h434 := scan 1146717 2035166 33 6 (by decide +kernel)
  have h435 := split_prime (n := 1146717) (s := 2035166) (p := 31) (r := 5) (by decide) h434 (fun _ => h433)
  have h436 := split_prime (n := 1146717) (s := 2035166) (p := 29) (r := 5) (by decide) h435 (fun _ => h432)
  have h437 := advance_search (n := 1146717) (s := 2035166) (p := 25) (r := 5) h436
  have h438 := split_prime (n := 1146717) (s := 2035166) (p := 23) (r := 5) (by decide) h437 (fun _ => h427)
  have h439 := advance_search (n := 1146717) (s := 2035166) (p := 21) (r := 5) h438
  have h440 := split_prime (n := 1146717) (s := 2035166) (p := 19) (r := 5) (by decide) h439 (fun _ => h416)
  have h441 := split_prime (n := 1146717) (s := 2035166) (p := 17) (r := 5) (by decide) h440 (fun _ => h415)
  have h442 := advance_search (n := 1146717) (s := 2035166) (p := 15) (r := 5) h441
  have h443 := power 88209 145369 13 2 6 (by decide +kernel)
  have h444 := split_power (n := 88209) (s := 145369) (p := 13) (e := 1) (r := 6) h442 h443
  have h445 := scan 88209 145369 15 7 (by decide +kernel)
  have h446 := split_prime (n := 88209) (s := 145369) (p := 13) (r := 6) (by decide) h445 (fun _ => h444)
  have h447 := power 729 1093 11 3 7 (by decide +kernel)
  have h448 := split_power (n := 729) (s := 1093) (p := 11) (e := 2) (r := 7) h446 h447
  have h449 := split_power (n := 729) (s := 1093) (p := 11) (e := 1) (r := 7) h414 h448
  have h450 := scan 161109 275436 19 6 (by decide +kernel)
  have h451 := power 52038207 93954280 23 1 4 (by decide +kernel)
  have h452 := scan 52038207 93954280 25 5 (by decide +kernel)
  have h453 := split_prime (n := 52038207) (s := 93954280) (p := 23) (r := 4) (by decide) h452 (fun _ => h451)
  have h454 := advance_search (n := 52038207) (s := 93954280) (p := 21) (r := 4) h453
  have h455 := power 2738853 4697714 19 2 5 (by decide +kernel)
  have h456 := split_power (n := 2738853) (s := 4697714) (p := 19) (e := 1) (r := 5) h454 h455
  have h457 := scan 2738853 4697714 21 6 (by decide +kernel)
  have h458 := split_prime (n := 2738853) (s := 4697714) (p := 19) (r := 5) (by decide) h457 (fun _ => h456)
  have h459 := power 9477 15302 17 3 6 (by decide +kernel)
  have h460 := split_power (n := 9477) (s := 15302) (p := 17) (e := 2) (r := 6) h458 h459
  have h461 := split_power (n := 9477) (s := 15302) (p := 17) (e := 1) (r := 6) h450 h460
  have h462 := scan 4141449 7344960 25 5 (by decide +kernel)
  have h463 := power 180063 306040 23 2 5 (by decide +kernel)
  have h464 := split_power (n := 180063) (s := 306040) (p := 23) (e := 1) (r := 5) h462 h463
  have h465 := scan 180063 306040 25 6 (by decide +kernel)
  have h466 := split_prime (n := 180063) (s := 306040) (p := 23) (r := 5) (by decide) h465 (fun _ => h464)
  have h467 := advance_search (n := 180063) (s := 306040) (p := 21) (r := 5) h466
  have h468 := power 9477 15302 19 2 6 (by decide +kernel)
  have h469 := split_power (n := 9477) (s := 15302) (p := 19) (e := 1) (r := 6) h467 h468
  have h470 := scan 9477 15302 21 7 (by decide +kernel)
  have h471 := split_prime (n := 9477) (s := 15302) (p := 19) (r := 6) (by decide) h470 (fun _ => h469)
  have h472 := split_prime (n := 9477) (s := 15302) (p := 17) (r := 6) (by decide) h471 (fun _ => h461)
  have h473 := advance_search (n := 9477) (s := 15302) (p := 15) (r := 6) h472
  have h474 := power 729 1093 13 2 7 (by decide +kernel)
  have h475 := split_power (n := 729) (s := 1093) (p := 13) (e := 1) (r := 7) h473 h474
  have h476 := scan 729 1093 15 8 (by decide +kernel)
  have h477 := split_prime (n := 729) (s := 1093) (p := 13) (r := 7) (by decide) h476 (fun _ => h475)
  have h478 := split_prime (n := 729) (s := 1093) (p := 11) (r := 7) (by decide) h477 (fun _ => h449)
  have h479 := advance_search (n := 729) (s := 1093) (p := 9) (r := 7) h478
  have h480 := split_prime (n := 729) (s := 1093) (p := 7) (r := 7) (by decide) h479 (fun _ => h269)
  exact h480

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem length9 : (State.scan 729 1093 7 9).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := power 729 1093 7 1 8 (by decide +kernel)
  have h2 := scan 729 1093 9 9 (by decide +kernel)
  have h3 := split_prime (n := 729) (s := 1093) (p := 7) (r := 8) (by decide) h2 (fun _ => h1)
  exact h3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem length10 : (State.scan 729 1093 7 10).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := scan 729 1093 7 10 (by decide +kernel)
  exact h1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem length11 : (State.scan 729 1093 7 11).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := scan 729 1093 7 11 (by decide +kernel)
  exact h1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd many count deficiency primeEq positive small noSubset
  apply prefixTinyImpossible (allowed := fun n => 9 ≤ n) _ value (by decide) noFive
    base prime coprime largest (by omega) odd many count deficiency primeEq bound positive noSubset small
  intro r lo hi hr
  have range : r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases range with rfl | rfl | rfl | rfl | rfl
  · exact length7
  · exact length8
  · exact length9
  · exact length10
  · exact length11
