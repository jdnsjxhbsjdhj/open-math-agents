import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-
The exponent of 3 is 8 and there are 7 distinct primes. Split the large
searches by the next prime or its exponent. Each remaining subtree is checked
by the kernel. Adapted Maurizio Parton’s search (with Codex, building on
the coordinate lemmas of #15985). The final prime occurs at least twice.
-/

namespace OddWeirdEightSevenPrimeSearchCoordinates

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


end OddWeirdEightSevenPrimeSearchCoordinates

namespace OddWeirdEightSevenPrimeSearchCoordinates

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

end OddWeirdEightSevenPrimeSearchCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdEightSevenPrimeSearchCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdEightSevenPrimeSearchCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdEightSevenPrimeSearchCoordinates

namespace OddWeirdEightSevenPrimeSearchCoordinates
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

end OddWeirdEightSevenPrimeSearchCoordinates

namespace OddWeirdEightSevenPrimeSearchCoordinates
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

end OddWeirdEightSevenPrimeSearchCoordinates






namespace OddWeirdEightSevenPrimeSearchTerminal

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

end OddWeirdEightSevenPrimeSearchTerminal

namespace OddWeirdEightSevenPrimeSearchArithmetic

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

end OddWeirdEightSevenPrimeSearchArithmetic

namespace OddWeirdEightSevenPrimeSearchFloors

open OddWeirdEightSevenPrimeSearchCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdEightSevenPrimeSearchArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdEightSevenPrimeSearchArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdEightSevenPrimeSearchFloors

namespace OddWeirdEightSevenPrimeSearchFloors

open OddWeirdEightSevenPrimeSearchCoordinates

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

end OddWeirdEightSevenPrimeSearchFloors

namespace OddWeirdEightSevenPrimeSearchFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdEightSevenPrimeSearchArithmetic.primeTest p = true := by
  change (if OddWeirdEightSevenPrimeSearchArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdEightSevenPrimeSearchArithmetic.primeTest p = true
  by_cases test : OddWeirdEightSevenPrimeSearchArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdEightSevenPrimeSearchArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdEightSevenPrimeSearchArithmetic.primeTest_true]
  · exact OddWeirdEightSevenPrimeSearchArithmetic.primeTest_true p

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

end OddWeirdEightSevenPrimeSearchFloors

namespace OddWeirdEightSevenPrimeSearchArithmetic

open OddWeirdEightSevenPrimeSearchCoordinates OddWeirdEightSevenPrimeSearchFloors

private def Candidate (b s q e : ℕ) : Prop :=
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdEightSevenPrimeSearchTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdEightSevenPrimeSearchTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdEightSevenPrimeSearchTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdEightSevenPrimeSearchTerminal.powerSum q e := by
  rw [divisorSum_append,samePowerSum]
  simp [divisorSum]

theorem close_size {n s p r : ℕ} (bound : 10^21 ≤ n*minimum p (r+1)) :
    Search n s p r := by
  intro xs count q e repeated fits candidate
  have size := minimum_le fits (last_repeated xs repeated)
  simp only [List.length_append,List.length_singleton,count,totalNumber] at size
  have total := bound.trans (Nat.mul_le_mul_left n size)
  have actual := candidate.2.2.2.1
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
  exact (not_le_of_gt candidate.2.1) le

private theorem close_common {n s p r g : ℕ} (tooLarge : 147 ≤ g) (base : g ∣ n) (sigma : g ∣ s) :
    Search n s p r := by
  intro xs _ q e _ _ candidate
  let twice := 2*((n*number xs)*q^e)
  let total := (s*divisorSum xs)*OddWeirdEightSevenPrimeSearchTerminal.powerSum q e
  have lt : twice<total := candidate.2.2.2.2.1
  have small : total<twice+147 := candidate.2.2.2.2.2
  have dividesBase : g ∣ twice := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left base _) _) _
  have dividesSigma : g ∣ total := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left sigma _) _
  have diffPos : 0<total-twice := by omega
  have min := Nat.le_of_dvd diffPos (Nat.dvd_sub dividesSigma dividesBase)
  omega

private theorem close_gcd {n s p r : ℕ} (tooLarge : 147 ≤ n.gcd s) : Search n s p r :=
  close_common tooLarge (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private theorem close_power_gcd {n s p e r : ℕ} (tooLarge : 147 ≤ n.gcd s) : Power n s p e r := by
  intro a _
  exact close_common tooLarge (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)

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
    have absurd := candidate.2.1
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
  have actual := candidate.2.2.2.2.1
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdEightSevenPrimeSearchTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdEightSevenPrimeSearchTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdEightSevenPrimeSearchTerminal.checkTerminal_sound check current.1 current.2.1.le
    current.2.2.1 lower repeated current.2.2.2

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
  decide (147 ≤ n.gcd s) || OddWeirdEightSevenPrimeSearchTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdEightSevenPrimeSearchTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdEightSevenPrimeSearchTerminal.lastPrime_eq current.1 current.2.1.le current.2.2.1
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

private def simpleBounds : State → Bool
  | .scan n s p r =>
      decide (147 ≤ n.gcd s) || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      decide (147 ≤ n.gcd s) || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
      decide (2*(n*p^e) ≤ s*powerSum p e) ||
      decide (1<p ∧ s*p*cachedNumerator (p+2) (r+1) ≤ 2*n*(p-1)*cachedDenominator (p+2) (r+1))

theorem simpleBounds_sound {st : State} (verified : simpleBounds st = true) : st.Closed := by
  cases st with
  | scan n s p r =>
    simp only [simpleBounds,Bool.or_eq_true,decide_eq_true_eq,cachedMinimum_eq,cachedNumerator_eq,cachedDenominator_eq] at verified
    rcases verified with (((common | size) | high) | ⟨positive,low⟩)
    · exact close_gcd common
    · exact close_size size
    · exact close_high high
    · exact close_low positive low
  | power n s p e r =>
    simp only [simpleBounds,Bool.or_eq_true,decide_eq_true_eq,cachedMinimum_eq,cachedNumerator_eq,cachedDenominator_eq] at verified
    rcases verified with (((common | ⟨positive,size⟩) | high) | ⟨positive,low⟩)
    · exact close_power_gcd common
    · exact close_power_size positive size
    · exact close_power_high high
    · exact close_power_low positive low

/- Skip composites before splitting. The table need not return an actual prime:
it suffices that the next possible prime is at least the returned bound. -/
private theorem advance_search {n s p r : ℕ}
    (after : Search n s (cachedAdvance p) (r+1)) : Search n s p (r+1) := by
  intro xs length q e repeated fits
  apply after xs length q e repeated
  cases xs with
  | nil => simp at length
  | cons a xs =>
    rcases a with ⟨t,k⟩
    rw [cachedAdvance_eq]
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
      (terminal x y (p+2) && lastPowers n s p fuel (a+1))

private theorem lastPowers_sound {n s p fuel a : ℕ} (hp : 0 < p)
    (verified : lastPowers n s p fuel a = true) : Power n s p a 0 := by
  induction fuel generalizing a with
  | zero => simp [lastPowers] at verified
  | succ fuel ih =>
    simp only [lastPowers,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at verified
    rcases verified with (size | high) | branch
    · exact close_power_size hp (size.trans (Nat.mul_le_mul_left _ (coarse_minimum (p+2) 0)))
    · exact close_power_high high
    · exact split_power (terminal_sound branch.1) (ih branch.2)

private def prefixHigh (n s p : ℕ) : Bool := decide (2*n*p ≤ s*(1+p))

private def automatic : ℕ → State → Bool
  | _, .scan n s p 0 => terminal n s p
  | _, .power n s p e 0 => decide (0 < p) && lastPowers n s p 44 e
  | 0, st => simpleBounds st
  | fuel+1, .power n s p e (r+1) => simpleBounds (.power n s p e (r+1)) ||
      (automatic fuel (.scan (n*p^e) (s*powerSum p e) (p+2) (r+1)) &&
        automatic fuel (.power n s p (e+1) (r+1)))
  | fuel+1, .scan n s p (r+1) =>
      decide (10^21 ≤ n*p^(r+3)) || simpleBounds (.scan n s p (r+1)) ||
      if prefixHigh n s p then
        let high := 2*((s/(2*n-s)-1)/2)+1
        decide (Odd high) && prefixHigh n s high && automatic fuel (.scan n s (high+2) (r+1))
      else
        let q := cachedAdvance p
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
      | succ r => exact simpleBounds_sound verified
    | scan n s p r =>
      cases r with
      | zero => exact terminal_sound verified
      | succ r => exact simpleBounds_sound verified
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
        · exact simpleBounds_sound simple
        · exact split_power (ih branch.1) (ih branch.2)
    | scan n s p r =>
      cases r with
      | zero => exact terminal_sound verified
      | succ r =>
        simp only [automatic,Bool.or_eq_true,decide_eq_true_eq] at verified
        rcases verified with (size | simple) | branch
        · exact close_size (size.trans (Nat.mul_le_mul_left _ (coarse_minimum p (r+1))))
        · exact simpleBounds_sound simple
        · by_cases upper : prefixHigh n s p = true
          · rw [if_pos upper] at branch
            simp only [Bool.and_eq_true,prefixHigh,decide_eq_true_eq] at branch
            exact split_jump branch.1.1 branch.1.2 (ih branch.2)
          · simp only [if_neg upper,Bool.and_eq_true,decide_eq_true_eq] at branch
            exact advance_search (split_prime branch.1.1 (ih branch.1.2) (fun _ => ih branch.2))

open OddWeirdEightSevenPrimeSearchCoordinates OddWeirdEightSevenPrimeSearchFloors ArithmeticFunction Finset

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

theorem noFiveTinyImpossible {b q e : ℕ} {allowed : ℕ → Prop}
    (branches : ∀ r : ℕ, 4 ≤ r → r ≤ 11 → allowed (r+2) → Search (3^b.factorization 3) (powerSum 3 (b.factorization 3)) 7 r)
    (vLo : 8 ≤ b.factorization 3) (noFive : ¬ 5 ∣ b)
    (base : 1 < b) (prime : q.Prime) (coprime : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q) (repeatPower : 2 ≤ e)
    (odd : Odd (b*q^e)) (many : 5 < (b*q^e).primeFactors.card)
    (count : allowed (b*q^e).primeFactors.card)
    (smallDeficiency : 0 < (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))
    (primeEq : (q : ℤ) = 2*(∑ d ∈ b.properDivisors, (d : ℤ))/
      ((b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))+2)
    (bound : b*q^e < 10^21)
    (excessPositive : 0 < (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ))
    (excessSmall : (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ) < 147) : False := by
  have bPos : 0 < b := by omega
  have three : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bPos.ne').mpr (by omega)
  obtain ⟨ys,coords,slotsLo,fits,_⟩ := noFiveBase three noFive prime largest repeatPower odd many
  have numCoordinates : number (primeCoordinates b) = b := primeCoordinates_prod bPos.ne'
  have num : 3^b.factorization 3*number ys = b := by
    simpa only [coords,number_cons] using numCoordinates
  have slotsHi : ys.length ≤ 11 := by
    by_contra! above
    have right := minimum_le fits (last_repeated ys repeatPower)
    simp only [List.length_append,List.length_singleton,totalNumber] at right
    have minTail := (minimum_mono_length (p:=7) (by decide)) (show 13≤ys.length+1 by omega)
    have minThree := Nat.pow_le_pow_right (by decide : 0<3) vLo
    have huge : 10^21 ≤ 3^8*minimum 7 13 := by decide +kernel
    have final : 3^8*minimum 7 13 ≤ b*q^e := by
      simpa only [← Nat.mul_assoc,num] using Nat.mul_le_mul minThree (minTail.trans right)
    exact bound.not_ge (huge.trans final)
  have isCoordinates : PrimeCoordinates (primeCoordinates b) :=
    ⟨fun _ mem => (primeCoordinates_prime_pos mem).1, primeCoordinates_pairwise b⟩
  have sumB : divisorSum (primeCoordinates b) = sigma 1 b := by
    rw [divisorSum_eq isCoordinates,numCoordinates,sigma_one_apply]
  rw [coords,divisorSum,List.map_cons,List.prod_cons] at sumB
  change powerSum 3 (b.factorization 3)*divisorSum ys = _ at sumB
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdEightSevenPrimeSearchTerminal.powerSum q e := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (coprime.pow_right _),sigma_one_apply_prime_pow prime,
      samePowerSum,powerSum_eq_sum]
  have partNat : sigma 1 b = (∑ d ∈ b.properDivisors,d)+b := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have part := congrArg (fun x : ℕ => (x:ℤ)) partNat
  push_cast at part
  have candidate : Candidate b (sigma 1 b) q e := by
    refine ⟨?_,?_,?_,bound,?_,?_⟩
    · omega
    · exact_mod_cast (show (sigma 1 b : ℤ) < 2*(b:ℤ) by linarith)
    · convert primeEq using 2 <;> congr 1 <;> linarith
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdEightSevenPrimeSearchTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdEightSevenPrimeSearchTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  have card : (b*q^e).primeFactors.card = ys.length+2 := by
    rw [Nat.primeFactors_mul bPos.ne' (pow_ne_zero _ prime.ne_zero),
      Nat.primeFactors_prime_pow (by omega : e ≠ 0) prime, Finset.union_singleton]
    rw [Finset.card_insert_of_notMem fun mem => (Nat.lt_irrefl _) (largest q mem)]
    have baseCard := primeCoordinates_length b
    rw [coords,List.length_cons] at baseCard
    omega
  have fitsCount : allowed (ys.length+2) := card ▸ count
  apply branches _ slotsLo slotsHi fitsCount ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdEightSevenPrimeSearchArithmetic

open OddWeirdEightSevenPrimeSearchArithmetic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem withoutSeven : (State.scan 6561 9841 9 5).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := scan 72171 118092 13 4 (by decide +kernel)
  have h2 := scan 793881 1308853 13 4 (by decide +kernel)
  have h3 := scan 8732691 14407224 13 4 (by decide +kernel)
  have h4 := power 6561 9841 11 4 4 (by decide +kernel)
  have h5 := split_power (n := 6561) (s := 9841) (p := 11) (e := 3) (r := 4) h3 h4
  have h6 := split_power (n := 6561) (s := 9841) (p := 11) (e := 2) (r := 4) h2 h5
  have h7 := split_power (n := 6561) (s := 9841) (p := 11) (e := 1) (r := 4) h1 h6
  have h8 := scan 6561 9841 13 5 (by decide +kernel)
  have h9 := split_prime (n := 6561) (s := 9841) (p := 11) (r := 4) (by decide) h8 (fun _ => h7)
  have h10 := split_prime (n := 6561) (s := 9841) (p := 9) (r := 4) (by decide) h9 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  exact h10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem singleSeven : (State.scan 45927 78728 9 4).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := power 8588349 17005248 101 1 1 (by decide +kernel)
  have h2 := power 8588349 17005248 103 1 1 (by decide +kernel)
  have h3 := power 8588349 17005248 107 1 1 (by decide +kernel)
  have h4 := power 8588349 17005248 109 1 1 (by decide +kernel)
  have h5 := power 8588349 17005248 113 1 1 (by decide +kernel)
  have h6 := scan 8588349 17005248 115 2 (by decide +kernel)
  have h7 := split_prime (n := 8588349) (s := 17005248) (p := 113) (r := 1) (by decide) h6 (fun _ => h5)
  have h8 := split_prime (n := 8588349) (s := 17005248) (p := 111) (r := 1) (by decide) h7 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h9 := split_prime (n := 8588349) (s := 17005248) (p := 109) (r := 1) (by decide) h8 (fun _ => h4)
  have h10 := split_prime (n := 8588349) (s := 17005248) (p := 107) (r := 1) (by decide) h9 (fun _ => h3)
  have h11 := split_prime (n := 8588349) (s := 17005248) (p := 105) (r := 1) (by decide) h10 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h12 := split_prime (n := 8588349) (s := 17005248) (p := 103) (r := 1) (by decide) h11 (fun _ => h2)
  have h13 := split_prime (n := 8588349) (s := 17005248) (p := 101) (r := 1) (by decide) h12 (fun _ => h1)
  have h14 := split_jump (n := 8588349) (s := 17005248) (p := 19) (B := 99) (r := 1) (by decide) (by decide) h13
  have h15 := power 146001933 290033952 149 1 1 (by decide +kernel)
  have h16 := power 146001933 290033952 151 1 1 (by decide +kernel)
  have h17 := power 146001933 290033952 157 1 1 (by decide +kernel)
  have h18 := power 146001933 290033952 163 1 1 (by decide +kernel)
  have h19 := power 146001933 290033952 167 1 1 (by decide +kernel)
  have h20 := power 146001933 290033952 173 1 1 (by decide +kernel)
  have h21 := power 146001933 290033952 179 1 1 (by decide +kernel)
  have h22 := power 146001933 290033952 181 1 1 (by decide +kernel)
  have h23 := power 146001933 290033952 191 1 1 (by decide +kernel)
  have h24 := power 146001933 290033952 193 1 1 (by decide +kernel)
  have h25 := power 146001933 290033952 197 1 1 (by decide +kernel)
  have h26 := power 146001933 290033952 199 1 1 (by decide +kernel)
  have h27 := power 146001933 290033952 211 1 1 (by decide +kernel)
  have h28 := power 146001933 290033952 223 1 1 (by decide +kernel)
  have h29 := power 146001933 290033952 227 1 1 (by decide +kernel)
  have h30 := power 146001933 290033952 229 1 1 (by decide +kernel)
  have h31 := scan 146001933 290033952 231 2 (by decide +kernel)
  have h32 := split_prime (n := 146001933) (s := 290033952) (p := 229) (r := 1) (by decide) h31 (fun _ => h30)
  have h33 := split_prime (n := 146001933) (s := 290033952) (p := 227) (r := 1) (by decide) h32 (fun _ => h29)
  have h34 := split_prime (n := 146001933) (s := 290033952) (p := 225) (r := 1) (by decide) h33 (fun hp => False.elim ((by decide : ¬ Nat.Prime 225) hp))
  have h35 := split_prime (n := 146001933) (s := 290033952) (p := 223) (r := 1) (by decide) h34 (fun _ => h28)
  have h36 := split_prime (n := 146001933) (s := 290033952) (p := 221) (r := 1) (by decide) h35 (fun hp => False.elim ((by decide : ¬ Nat.Prime 221) hp))
  have h37 := split_prime (n := 146001933) (s := 290033952) (p := 219) (r := 1) (by decide) h36 (fun hp => False.elim ((by decide : ¬ Nat.Prime 219) hp))
  have h38 := split_prime (n := 146001933) (s := 290033952) (p := 217) (r := 1) (by decide) h37 (fun hp => False.elim ((by decide : ¬ Nat.Prime 217) hp))
  have h39 := split_prime (n := 146001933) (s := 290033952) (p := 215) (r := 1) (by decide) h38 (fun hp => False.elim ((by decide : ¬ Nat.Prime 215) hp))
  have h40 := split_prime (n := 146001933) (s := 290033952) (p := 213) (r := 1) (by decide) h39 (fun hp => False.elim ((by decide : ¬ Nat.Prime 213) hp))
  have h41 := split_prime (n := 146001933) (s := 290033952) (p := 211) (r := 1) (by decide) h40 (fun _ => h27)
  have h42 := split_prime (n := 146001933) (s := 290033952) (p := 209) (r := 1) (by decide) h41 (fun hp => False.elim ((by decide : ¬ Nat.Prime 209) hp))
  have h43 := split_prime (n := 146001933) (s := 290033952) (p := 207) (r := 1) (by decide) h42 (fun hp => False.elim ((by decide : ¬ Nat.Prime 207) hp))
  have h44 := split_prime (n := 146001933) (s := 290033952) (p := 205) (r := 1) (by decide) h43 (fun hp => False.elim ((by decide : ¬ Nat.Prime 205) hp))
  have h45 := split_prime (n := 146001933) (s := 290033952) (p := 203) (r := 1) (by decide) h44 (fun hp => False.elim ((by decide : ¬ Nat.Prime 203) hp))
  have h46 := split_prime (n := 146001933) (s := 290033952) (p := 201) (r := 1) (by decide) h45 (fun hp => False.elim ((by decide : ¬ Nat.Prime 201) hp))
  have h47 := split_prime (n := 146001933) (s := 290033952) (p := 199) (r := 1) (by decide) h46 (fun _ => h26)
  have h48 := split_prime (n := 146001933) (s := 290033952) (p := 197) (r := 1) (by decide) h47 (fun _ => h25)
  have h49 := split_prime (n := 146001933) (s := 290033952) (p := 195) (r := 1) (by decide) h48 (fun hp => False.elim ((by decide : ¬ Nat.Prime 195) hp))
  have h50 := split_prime (n := 146001933) (s := 290033952) (p := 193) (r := 1) (by decide) h49 (fun _ => h24)
  have h51 := split_prime (n := 146001933) (s := 290033952) (p := 191) (r := 1) (by decide) h50 (fun _ => h23)
  have h52 := split_prime (n := 146001933) (s := 290033952) (p := 189) (r := 1) (by decide) h51 (fun hp => False.elim ((by decide : ¬ Nat.Prime 189) hp))
  have h53 := split_prime (n := 146001933) (s := 290033952) (p := 187) (r := 1) (by decide) h52 (fun hp => False.elim ((by decide : ¬ Nat.Prime 187) hp))
  have h54 := split_prime (n := 146001933) (s := 290033952) (p := 185) (r := 1) (by decide) h53 (fun hp => False.elim ((by decide : ¬ Nat.Prime 185) hp))
  have h55 := split_prime (n := 146001933) (s := 290033952) (p := 183) (r := 1) (by decide) h54 (fun hp => False.elim ((by decide : ¬ Nat.Prime 183) hp))
  have h56 := split_prime (n := 146001933) (s := 290033952) (p := 181) (r := 1) (by decide) h55 (fun _ => h22)
  have h57 := split_prime (n := 146001933) (s := 290033952) (p := 179) (r := 1) (by decide) h56 (fun _ => h21)
  have h58 := split_prime (n := 146001933) (s := 290033952) (p := 177) (r := 1) (by decide) h57 (fun hp => False.elim ((by decide : ¬ Nat.Prime 177) hp))
  have h59 := split_prime (n := 146001933) (s := 290033952) (p := 175) (r := 1) (by decide) h58 (fun hp => False.elim ((by decide : ¬ Nat.Prime 175) hp))
  have h60 := split_prime (n := 146001933) (s := 290033952) (p := 173) (r := 1) (by decide) h59 (fun _ => h20)
  have h61 := split_prime (n := 146001933) (s := 290033952) (p := 171) (r := 1) (by decide) h60 (fun hp => False.elim ((by decide : ¬ Nat.Prime 171) hp))
  have h62 := split_prime (n := 146001933) (s := 290033952) (p := 169) (r := 1) (by decide) h61 (fun hp => False.elim ((by decide : ¬ Nat.Prime 169) hp))
  have h63 := split_prime (n := 146001933) (s := 290033952) (p := 167) (r := 1) (by decide) h62 (fun _ => h19)
  have h64 := split_prime (n := 146001933) (s := 290033952) (p := 165) (r := 1) (by decide) h63 (fun hp => False.elim ((by decide : ¬ Nat.Prime 165) hp))
  have h65 := split_prime (n := 146001933) (s := 290033952) (p := 163) (r := 1) (by decide) h64 (fun _ => h18)
  have h66 := split_prime (n := 146001933) (s := 290033952) (p := 161) (r := 1) (by decide) h65 (fun hp => False.elim ((by decide : ¬ Nat.Prime 161) hp))
  have h67 := split_prime (n := 146001933) (s := 290033952) (p := 159) (r := 1) (by decide) h66 (fun hp => False.elim ((by decide : ¬ Nat.Prime 159) hp))
  have h68 := split_prime (n := 146001933) (s := 290033952) (p := 157) (r := 1) (by decide) h67 (fun _ => h17)
  have h69 := split_prime (n := 146001933) (s := 290033952) (p := 155) (r := 1) (by decide) h68 (fun hp => False.elim ((by decide : ¬ Nat.Prime 155) hp))
  have h70 := split_prime (n := 146001933) (s := 290033952) (p := 153) (r := 1) (by decide) h69 (fun hp => False.elim ((by decide : ¬ Nat.Prime 153) hp))
  have h71 := split_prime (n := 146001933) (s := 290033952) (p := 151) (r := 1) (by decide) h70 (fun _ => h16)
  have h72 := split_prime (n := 146001933) (s := 290033952) (p := 149) (r := 1) (by decide) h71 (fun _ => h15)
  have h73 := split_jump (n := 146001933) (s := 290033952) (p := 19) (B := 147) (r := 1) (by decide) (by decide) h72
  have h74 := scan 2482032861 4931521920 19 2 (by decide +kernel)
  have h75 := power 505197 944736 17 4 2 (by decide +kernel)
  have h76 := split_power (n := 505197) (s := 944736) (p := 17) (e := 3) (r := 2) h74 h75
  have h77 := split_power (n := 505197) (s := 944736) (p := 17) (e := 2) (r := 2) h73 h76
  have h78 := split_power (n := 505197) (s := 944736) (p := 17) (e := 1) (r := 2) h14 h77
  have h79 := power 9598743 18894720 67 1 1 (by decide +kernel)
  have h80 := power 9598743 18894720 71 1 1 (by decide +kernel)
  have h81 := scan 9598743 18894720 73 2 (by decide +kernel)
  have h82 := split_prime (n := 9598743) (s := 18894720) (p := 71) (r := 1) (by decide) h81 (fun _ => h80)
  have h83 := split_prime (n := 9598743) (s := 18894720) (p := 69) (r := 1) (by decide) h82 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h84 := split_prime (n := 9598743) (s := 18894720) (p := 67) (r := 1) (by decide) h83 (fun _ => h79)
  have h85 := split_prime (n := 9598743) (s := 18894720) (p := 65) (r := 1) (by decide) h84 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h86 := split_prime (n := 9598743) (s := 18894720) (p := 63) (r := 1) (by decide) h85 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h87 := split_jump (n := 9598743) (s := 18894720) (p := 21) (B := 61) (r := 1) (by decide) (by decide) h86
  have h88 := scan 182376117 359944416 21 2 (by decide +kernel)
  have h89 := power 505197 944736 19 3 2 (by decide +kernel)
  have h90 := split_power (n := 505197) (s := 944736) (p := 19) (e := 2) (r := 2) h88 h89
  have h91 := split_power (n := 505197) (s := 944736) (p := 19) (e := 1) (r := 2) h87 h90
  have h92 := scan 11619531 22673664 25 2 (by decide +kernel)
  have h93 := power 505197 944736 23 2 2 (by decide +kernel)
  have h94 := split_power (n := 505197) (s := 944736) (p := 23) (e := 1) (r := 2) h92 h93
  have h95 := scan 14650713 28342080 31 2 (by decide +kernel)
  have h96 := power 505197 944736 29 2 2 (by decide +kernel)
  have h97 := split_power (n := 505197) (s := 944736) (p := 29) (e := 1) (r := 2) h95 h96
  have h98 := power 505197 944736 31 1 2 (by decide +kernel)
  have h99 := scan 505197 944736 33 3 (by decide +kernel)
  have h100 := split_prime (n := 505197) (s := 944736) (p := 31) (r := 2) (by decide) h99 (fun _ => h98)
  have h101 := split_prime (n := 505197) (s := 944736) (p := 29) (r := 2) (by decide) h100 (fun _ => h97)
  have h102 := split_prime (n := 505197) (s := 944736) (p := 27) (r := 2) (by decide) h101 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h103 := split_prime (n := 505197) (s := 944736) (p := 25) (r := 2) (by decide) h102 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h104 := split_prime (n := 505197) (s := 944736) (p := 23) (r := 2) (by decide) h103 (fun _ => h94)
  have h105 := split_prime (n := 505197) (s := 944736) (p := 21) (r := 2) (by decide) h104 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h106 := split_prime (n := 505197) (s := 944736) (p := 19) (r := 2) (by decide) h105 (fun _ => h91)
  have h107 := split_prime (n := 505197) (s := 944736) (p := 17) (r := 2) (by decide) h106 (fun _ => h78)
  have h108 := split_prime (n := 505197) (s := 944736) (p := 15) (r := 2) (by decide) h107 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h109 := split_jump (n := 505197) (s := 944736) (p := 13) (B := 13) (r := 2) (by decide) (by decide) h108
  have h110 := power 94471839 188474832 409 1 1 (by decide +kernel)
  have h111 := power 94471839 188474832 419 1 1 (by decide +kernel)
  have h112 := power 94471839 188474832 421 1 1 (by decide +kernel)
  have h113 := power 94471839 188474832 431 1 1 (by decide +kernel)
  have h114 := power 94471839 188474832 433 1 1 (by decide +kernel)
  have h115 := power 94471839 188474832 439 1 1 (by decide +kernel)
  have h116 := power 94471839 188474832 443 1 1 (by decide +kernel)
  have h117 := power 94471839 188474832 449 1 1 (by decide +kernel)
  have h118 := power 94471839 188474832 457 1 1 (by decide +kernel)
  have h119 := power 94471839 188474832 461 1 1 (by decide +kernel)
  have h120 := power 94471839 188474832 463 1 1 (by decide +kernel)
  have h121 := power 94471839 188474832 467 1 1 (by decide +kernel)
  have h122 := power 94471839 188474832 479 1 1 (by decide +kernel)
  have h123 := power 94471839 188474832 487 1 1 (by decide +kernel)
  have h124 := power 94471839 188474832 491 1 1 (by decide +kernel)
  have h125 := power 94471839 188474832 499 1 1 (by decide +kernel)
  have h126 := power 94471839 188474832 503 1 1 (by decide +kernel)
  have h127 := power 94471839 188474832 509 1 1 (by decide +kernel)
  have h128 := power 94471839 188474832 521 1 1 (by decide +kernel)
  have h129 := power 94471839 188474832 523 1 1 (by decide +kernel)
  have h130 := power 94471839 188474832 541 1 1 (by decide +kernel)
  have h131 := power 94471839 188474832 547 1 1 (by decide +kernel)
  have h132 := power 94471839 188474832 557 1 1 (by decide +kernel)
  have h133 := power 94471839 188474832 563 1 1 (by decide +kernel)
  have h134 := power 94471839 188474832 569 1 1 (by decide +kernel)
  have h135 := power 94471839 188474832 571 1 1 (by decide +kernel)
  have h136 := power 94471839 188474832 577 1 1 (by decide +kernel)
  have h137 := power 94471839 188474832 587 1 1 (by decide +kernel)
  have h138 := power 94471839 188474832 593 1 1 (by decide +kernel)
  have h139 := power 94471839 188474832 599 1 1 (by decide +kernel)
  have h140 := power 94471839 188474832 601 1 1 (by decide +kernel)
  have h141 := power 94471839 188474832 607 1 1 (by decide +kernel)
  have h142 := power 94471839 188474832 613 1 1 (by decide +kernel)
  have h143 := power 94471839 188474832 617 1 1 (by decide +kernel)
  have h144 := power 94471839 188474832 619 1 1 (by decide +kernel)
  have h145 := power 94471839 188474832 631 1 1 (by decide +kernel)
  have h146 := power 94471839 188474832 641 1 1 (by decide +kernel)
  have h147 := power 94471839 188474832 643 1 1 (by decide +kernel)
  have h148 := power 94471839 188474832 647 1 1 (by decide +kernel)
  have h149 := power 94471839 188474832 653 1 1 (by decide +kernel)
  have h150 := power 94471839 188474832 659 1 1 (by decide +kernel)
  have h151 := power 94471839 188474832 661 1 1 (by decide +kernel)
  have h152 := power 94471839 188474832 673 1 1 (by decide +kernel)
  have h153 := power 94471839 188474832 677 1 1 (by decide +kernel)
  have h154 := power 94471839 188474832 683 1 1 (by decide +kernel)
  have h155 := power 94471839 188474832 691 1 1 (by decide +kernel)
  have h156 := power 94471839 188474832 701 1 1 (by decide +kernel)
  have h157 := power 94471839 188474832 709 1 1 (by decide +kernel)
  have h158 := power 94471839 188474832 719 1 1 (by decide +kernel)
  have h159 := power 94471839 188474832 727 1 1 (by decide +kernel)
  have h160 := power 94471839 188474832 733 1 1 (by decide +kernel)
  have h161 := power 94471839 188474832 739 1 1 (by decide +kernel)
  have h162 := power 94471839 188474832 743 1 1 (by decide +kernel)
  have h163 := power 94471839 188474832 751 1 1 (by decide +kernel)
  have h164 := power 94471839 188474832 757 1 1 (by decide +kernel)
  have h165 := power 94471839 188474832 761 1 1 (by decide +kernel)
  have h166 := power 94471839 188474832 769 1 1 (by decide +kernel)
  have h167 := power 94471839 188474832 773 1 1 (by decide +kernel)
  have h168 := power 94471839 188474832 787 1 1 (by decide +kernel)
  have h169 := power 94471839 188474832 797 1 1 (by decide +kernel)
  have h170 := power 94471839 188474832 809 1 1 (by decide +kernel)
  have h171 := power 94471839 188474832 811 1 1 (by decide +kernel)
  have h172 := scan 94471839 188474832 813 2 (by decide +kernel)
  have h173 := split_prime (n := 94471839) (s := 188474832) (p := 811) (r := 1) (by decide) h172 (fun _ => h171)
  have h174 := split_prime (n := 94471839) (s := 188474832) (p := 809) (r := 1) (by decide) h173 (fun _ => h170)
  have h175 := split_prime (n := 94471839) (s := 188474832) (p := 807) (r := 1) (by decide) h174 (fun hp => False.elim ((by decide : ¬ Nat.Prime 807) hp))
  have h176 := split_prime (n := 94471839) (s := 188474832) (p := 805) (r := 1) (by decide) h175 (fun hp => False.elim ((by decide : ¬ Nat.Prime 805) hp))
  have h177 := split_prime (n := 94471839) (s := 188474832) (p := 803) (r := 1) (by decide) h176 (fun hp => False.elim ((by decide : ¬ Nat.Prime 803) hp))
  have h178 := split_prime (n := 94471839) (s := 188474832) (p := 801) (r := 1) (by decide) h177 (fun hp => False.elim ((by decide : ¬ Nat.Prime 801) hp))
  have h179 := split_prime (n := 94471839) (s := 188474832) (p := 799) (r := 1) (by decide) h178 (fun hp => False.elim ((by decide : ¬ Nat.Prime 799) hp))
  have h180 := split_prime (n := 94471839) (s := 188474832) (p := 797) (r := 1) (by decide) h179 (fun _ => h169)
  have h181 := split_prime (n := 94471839) (s := 188474832) (p := 795) (r := 1) (by decide) h180 (fun hp => False.elim ((by decide : ¬ Nat.Prime 795) hp))
  have h182 := split_prime (n := 94471839) (s := 188474832) (p := 793) (r := 1) (by decide) h181 (fun hp => False.elim ((by decide : ¬ Nat.Prime 793) hp))
  have h183 := split_prime (n := 94471839) (s := 188474832) (p := 791) (r := 1) (by decide) h182 (fun hp => False.elim ((by decide : ¬ Nat.Prime 791) hp))
  have h184 := split_prime (n := 94471839) (s := 188474832) (p := 789) (r := 1) (by decide) h183 (fun hp => False.elim ((by decide : ¬ Nat.Prime 789) hp))
  have h185 := split_prime (n := 94471839) (s := 188474832) (p := 787) (r := 1) (by decide) h184 (fun _ => h168)
  have h186 := split_prime (n := 94471839) (s := 188474832) (p := 785) (r := 1) (by decide) h185 (fun hp => False.elim ((by decide : ¬ Nat.Prime 785) hp))
  have h187 := split_prime (n := 94471839) (s := 188474832) (p := 783) (r := 1) (by decide) h186 (fun hp => False.elim ((by decide : ¬ Nat.Prime 783) hp))
  have h188 := split_prime (n := 94471839) (s := 188474832) (p := 781) (r := 1) (by decide) h187 (fun hp => False.elim ((by decide : ¬ Nat.Prime 781) hp))
  have h189 := split_prime (n := 94471839) (s := 188474832) (p := 779) (r := 1) (by decide) h188 (fun hp => False.elim ((by decide : ¬ Nat.Prime 779) hp))
  have h190 := split_prime (n := 94471839) (s := 188474832) (p := 777) (r := 1) (by decide) h189 (fun hp => False.elim ((by decide : ¬ Nat.Prime 777) hp))
  have h191 := split_prime (n := 94471839) (s := 188474832) (p := 775) (r := 1) (by decide) h190 (fun hp => False.elim ((by decide : ¬ Nat.Prime 775) hp))
  have h192 := split_prime (n := 94471839) (s := 188474832) (p := 773) (r := 1) (by decide) h191 (fun _ => h167)
  have h193 := split_prime (n := 94471839) (s := 188474832) (p := 771) (r := 1) (by decide) h192 (fun hp => False.elim ((by decide : ¬ Nat.Prime 771) hp))
  have h194 := split_prime (n := 94471839) (s := 188474832) (p := 769) (r := 1) (by decide) h193 (fun _ => h166)
  have h195 := split_prime (n := 94471839) (s := 188474832) (p := 767) (r := 1) (by decide) h194 (fun hp => False.elim ((by decide : ¬ Nat.Prime 767) hp))
  have h196 := split_prime (n := 94471839) (s := 188474832) (p := 765) (r := 1) (by decide) h195 (fun hp => False.elim ((by decide : ¬ Nat.Prime 765) hp))
  have h197 := split_prime (n := 94471839) (s := 188474832) (p := 763) (r := 1) (by decide) h196 (fun hp => False.elim ((by decide : ¬ Nat.Prime 763) hp))
  have h198 := split_prime (n := 94471839) (s := 188474832) (p := 761) (r := 1) (by decide) h197 (fun _ => h165)
  have h199 := split_prime (n := 94471839) (s := 188474832) (p := 759) (r := 1) (by decide) h198 (fun hp => False.elim ((by decide : ¬ Nat.Prime 759) hp))
  have h200 := split_prime (n := 94471839) (s := 188474832) (p := 757) (r := 1) (by decide) h199 (fun _ => h164)
  have h201 := split_prime (n := 94471839) (s := 188474832) (p := 755) (r := 1) (by decide) h200 (fun hp => False.elim ((by decide : ¬ Nat.Prime 755) hp))
  have h202 := split_prime (n := 94471839) (s := 188474832) (p := 753) (r := 1) (by decide) h201 (fun hp => False.elim ((by decide : ¬ Nat.Prime 753) hp))
  have h203 := split_prime (n := 94471839) (s := 188474832) (p := 751) (r := 1) (by decide) h202 (fun _ => h163)
  have h204 := split_prime (n := 94471839) (s := 188474832) (p := 749) (r := 1) (by decide) h203 (fun hp => False.elim ((by decide : ¬ Nat.Prime 749) hp))
  have h205 := split_prime (n := 94471839) (s := 188474832) (p := 747) (r := 1) (by decide) h204 (fun hp => False.elim ((by decide : ¬ Nat.Prime 747) hp))
  have h206 := split_prime (n := 94471839) (s := 188474832) (p := 745) (r := 1) (by decide) h205 (fun hp => False.elim ((by decide : ¬ Nat.Prime 745) hp))
  have h207 := split_prime (n := 94471839) (s := 188474832) (p := 743) (r := 1) (by decide) h206 (fun _ => h162)
  have h208 := split_prime (n := 94471839) (s := 188474832) (p := 741) (r := 1) (by decide) h207 (fun hp => False.elim ((by decide : ¬ Nat.Prime 741) hp))
  have h209 := split_prime (n := 94471839) (s := 188474832) (p := 739) (r := 1) (by decide) h208 (fun _ => h161)
  have h210 := split_prime (n := 94471839) (s := 188474832) (p := 737) (r := 1) (by decide) h209 (fun hp => False.elim ((by decide : ¬ Nat.Prime 737) hp))
  have h211 := split_prime (n := 94471839) (s := 188474832) (p := 735) (r := 1) (by decide) h210 (fun hp => False.elim ((by decide : ¬ Nat.Prime 735) hp))
  have h212 := split_prime (n := 94471839) (s := 188474832) (p := 733) (r := 1) (by decide) h211 (fun _ => h160)
  have h213 := split_prime (n := 94471839) (s := 188474832) (p := 731) (r := 1) (by decide) h212 (fun hp => False.elim ((by decide : ¬ Nat.Prime 731) hp))
  have h214 := split_prime (n := 94471839) (s := 188474832) (p := 729) (r := 1) (by decide) h213 (fun hp => False.elim ((by decide : ¬ Nat.Prime 729) hp))
  have h215 := split_prime (n := 94471839) (s := 188474832) (p := 727) (r := 1) (by decide) h214 (fun _ => h159)
  have h216 := split_prime (n := 94471839) (s := 188474832) (p := 725) (r := 1) (by decide) h215 (fun hp => False.elim ((by decide : ¬ Nat.Prime 725) hp))
  have h217 := split_prime (n := 94471839) (s := 188474832) (p := 723) (r := 1) (by decide) h216 (fun hp => False.elim ((by decide : ¬ Nat.Prime 723) hp))
  have h218 := split_prime (n := 94471839) (s := 188474832) (p := 721) (r := 1) (by decide) h217 (fun hp => False.elim ((by decide : ¬ Nat.Prime 721) hp))
  have h219 := split_prime (n := 94471839) (s := 188474832) (p := 719) (r := 1) (by decide) h218 (fun _ => h158)
  have h220 := split_prime (n := 94471839) (s := 188474832) (p := 717) (r := 1) (by decide) h219 (fun hp => False.elim ((by decide : ¬ Nat.Prime 717) hp))
  have h221 := split_prime (n := 94471839) (s := 188474832) (p := 715) (r := 1) (by decide) h220 (fun hp => False.elim ((by decide : ¬ Nat.Prime 715) hp))
  have h222 := split_prime (n := 94471839) (s := 188474832) (p := 713) (r := 1) (by decide) h221 (fun hp => False.elim ((by decide : ¬ Nat.Prime 713) hp))
  have h223 := split_prime (n := 94471839) (s := 188474832) (p := 711) (r := 1) (by decide) h222 (fun hp => False.elim ((by decide : ¬ Nat.Prime 711) hp))
  have h224 := split_prime (n := 94471839) (s := 188474832) (p := 709) (r := 1) (by decide) h223 (fun _ => h157)
  have h225 := split_prime (n := 94471839) (s := 188474832) (p := 707) (r := 1) (by decide) h224 (fun hp => False.elim ((by decide : ¬ Nat.Prime 707) hp))
  have h226 := split_prime (n := 94471839) (s := 188474832) (p := 705) (r := 1) (by decide) h225 (fun hp => False.elim ((by decide : ¬ Nat.Prime 705) hp))
  have h227 := split_prime (n := 94471839) (s := 188474832) (p := 703) (r := 1) (by decide) h226 (fun hp => False.elim ((by decide : ¬ Nat.Prime 703) hp))
  have h228 := split_prime (n := 94471839) (s := 188474832) (p := 701) (r := 1) (by decide) h227 (fun _ => h156)
  have h229 := split_prime (n := 94471839) (s := 188474832) (p := 699) (r := 1) (by decide) h228 (fun hp => False.elim ((by decide : ¬ Nat.Prime 699) hp))
  have h230 := split_prime (n := 94471839) (s := 188474832) (p := 697) (r := 1) (by decide) h229 (fun hp => False.elim ((by decide : ¬ Nat.Prime 697) hp))
  have h231 := split_prime (n := 94471839) (s := 188474832) (p := 695) (r := 1) (by decide) h230 (fun hp => False.elim ((by decide : ¬ Nat.Prime 695) hp))
  have h232 := split_prime (n := 94471839) (s := 188474832) (p := 693) (r := 1) (by decide) h231 (fun hp => False.elim ((by decide : ¬ Nat.Prime 693) hp))
  have h233 := split_prime (n := 94471839) (s := 188474832) (p := 691) (r := 1) (by decide) h232 (fun _ => h155)
  have h234 := split_prime (n := 94471839) (s := 188474832) (p := 689) (r := 1) (by decide) h233 (fun hp => False.elim ((by decide : ¬ Nat.Prime 689) hp))
  have h235 := split_prime (n := 94471839) (s := 188474832) (p := 687) (r := 1) (by decide) h234 (fun hp => False.elim ((by decide : ¬ Nat.Prime 687) hp))
  have h236 := split_prime (n := 94471839) (s := 188474832) (p := 685) (r := 1) (by decide) h235 (fun hp => False.elim ((by decide : ¬ Nat.Prime 685) hp))
  have h237 := split_prime (n := 94471839) (s := 188474832) (p := 683) (r := 1) (by decide) h236 (fun _ => h154)
  have h238 := split_prime (n := 94471839) (s := 188474832) (p := 681) (r := 1) (by decide) h237 (fun hp => False.elim ((by decide : ¬ Nat.Prime 681) hp))
  have h239 := split_prime (n := 94471839) (s := 188474832) (p := 679) (r := 1) (by decide) h238 (fun hp => False.elim ((by decide : ¬ Nat.Prime 679) hp))
  have h240 := split_prime (n := 94471839) (s := 188474832) (p := 677) (r := 1) (by decide) h239 (fun _ => h153)
  have h241 := split_prime (n := 94471839) (s := 188474832) (p := 675) (r := 1) (by decide) h240 (fun hp => False.elim ((by decide : ¬ Nat.Prime 675) hp))
  have h242 := split_prime (n := 94471839) (s := 188474832) (p := 673) (r := 1) (by decide) h241 (fun _ => h152)
  have h243 := split_prime (n := 94471839) (s := 188474832) (p := 671) (r := 1) (by decide) h242 (fun hp => False.elim ((by decide : ¬ Nat.Prime 671) hp))
  have h244 := split_prime (n := 94471839) (s := 188474832) (p := 669) (r := 1) (by decide) h243 (fun hp => False.elim ((by decide : ¬ Nat.Prime 669) hp))
  have h245 := split_prime (n := 94471839) (s := 188474832) (p := 667) (r := 1) (by decide) h244 (fun hp => False.elim ((by decide : ¬ Nat.Prime 667) hp))
  have h246 := split_prime (n := 94471839) (s := 188474832) (p := 665) (r := 1) (by decide) h245 (fun hp => False.elim ((by decide : ¬ Nat.Prime 665) hp))
  have h247 := split_prime (n := 94471839) (s := 188474832) (p := 663) (r := 1) (by decide) h246 (fun hp => False.elim ((by decide : ¬ Nat.Prime 663) hp))
  have h248 := split_prime (n := 94471839) (s := 188474832) (p := 661) (r := 1) (by decide) h247 (fun _ => h151)
  have h249 := split_prime (n := 94471839) (s := 188474832) (p := 659) (r := 1) (by decide) h248 (fun _ => h150)
  have h250 := split_prime (n := 94471839) (s := 188474832) (p := 657) (r := 1) (by decide) h249 (fun hp => False.elim ((by decide : ¬ Nat.Prime 657) hp))
  have h251 := split_prime (n := 94471839) (s := 188474832) (p := 655) (r := 1) (by decide) h250 (fun hp => False.elim ((by decide : ¬ Nat.Prime 655) hp))
  have h252 := split_prime (n := 94471839) (s := 188474832) (p := 653) (r := 1) (by decide) h251 (fun _ => h149)
  have h253 := split_prime (n := 94471839) (s := 188474832) (p := 651) (r := 1) (by decide) h252 (fun hp => False.elim ((by decide : ¬ Nat.Prime 651) hp))
  have h254 := split_prime (n := 94471839) (s := 188474832) (p := 649) (r := 1) (by decide) h253 (fun hp => False.elim ((by decide : ¬ Nat.Prime 649) hp))
  have h255 := split_prime (n := 94471839) (s := 188474832) (p := 647) (r := 1) (by decide) h254 (fun _ => h148)
  have h256 := split_prime (n := 94471839) (s := 188474832) (p := 645) (r := 1) (by decide) h255 (fun hp => False.elim ((by decide : ¬ Nat.Prime 645) hp))
  have h257 := split_prime (n := 94471839) (s := 188474832) (p := 643) (r := 1) (by decide) h256 (fun _ => h147)
  have h258 := split_prime (n := 94471839) (s := 188474832) (p := 641) (r := 1) (by decide) h257 (fun _ => h146)
  have h259 := split_prime (n := 94471839) (s := 188474832) (p := 639) (r := 1) (by decide) h258 (fun hp => False.elim ((by decide : ¬ Nat.Prime 639) hp))
  have h260 := split_prime (n := 94471839) (s := 188474832) (p := 637) (r := 1) (by decide) h259 (fun hp => False.elim ((by decide : ¬ Nat.Prime 637) hp))
  have h261 := split_prime (n := 94471839) (s := 188474832) (p := 635) (r := 1) (by decide) h260 (fun hp => False.elim ((by decide : ¬ Nat.Prime 635) hp))
  have h262 := split_prime (n := 94471839) (s := 188474832) (p := 633) (r := 1) (by decide) h261 (fun hp => False.elim ((by decide : ¬ Nat.Prime 633) hp))
  have h263 := split_prime (n := 94471839) (s := 188474832) (p := 631) (r := 1) (by decide) h262 (fun _ => h145)
  have h264 := split_prime (n := 94471839) (s := 188474832) (p := 629) (r := 1) (by decide) h263 (fun hp => False.elim ((by decide : ¬ Nat.Prime 629) hp))
  have h265 := split_prime (n := 94471839) (s := 188474832) (p := 627) (r := 1) (by decide) h264 (fun hp => False.elim ((by decide : ¬ Nat.Prime 627) hp))
  have h266 := split_prime (n := 94471839) (s := 188474832) (p := 625) (r := 1) (by decide) h265 (fun hp => False.elim ((by decide : ¬ Nat.Prime 625) hp))
  have h267 := split_prime (n := 94471839) (s := 188474832) (p := 623) (r := 1) (by decide) h266 (fun hp => False.elim ((by decide : ¬ Nat.Prime 623) hp))
  have h268 := split_prime (n := 94471839) (s := 188474832) (p := 621) (r := 1) (by decide) h267 (fun hp => False.elim ((by decide : ¬ Nat.Prime 621) hp))
  have h269 := split_prime (n := 94471839) (s := 188474832) (p := 619) (r := 1) (by decide) h268 (fun _ => h144)
  have h270 := split_prime (n := 94471839) (s := 188474832) (p := 617) (r := 1) (by decide) h269 (fun _ => h143)
  have h271 := split_prime (n := 94471839) (s := 188474832) (p := 615) (r := 1) (by decide) h270 (fun hp => False.elim ((by decide : ¬ Nat.Prime 615) hp))
  have h272 := split_prime (n := 94471839) (s := 188474832) (p := 613) (r := 1) (by decide) h271 (fun _ => h142)
  have h273 := split_prime (n := 94471839) (s := 188474832) (p := 611) (r := 1) (by decide) h272 (fun hp => False.elim ((by decide : ¬ Nat.Prime 611) hp))
  have h274 := split_prime (n := 94471839) (s := 188474832) (p := 609) (r := 1) (by decide) h273 (fun hp => False.elim ((by decide : ¬ Nat.Prime 609) hp))
  have h275 := split_prime (n := 94471839) (s := 188474832) (p := 607) (r := 1) (by decide) h274 (fun _ => h141)
  have h276 := split_prime (n := 94471839) (s := 188474832) (p := 605) (r := 1) (by decide) h275 (fun hp => False.elim ((by decide : ¬ Nat.Prime 605) hp))
  have h277 := split_prime (n := 94471839) (s := 188474832) (p := 603) (r := 1) (by decide) h276 (fun hp => False.elim ((by decide : ¬ Nat.Prime 603) hp))
  have h278 := split_prime (n := 94471839) (s := 188474832) (p := 601) (r := 1) (by decide) h277 (fun _ => h140)
  have h279 := split_prime (n := 94471839) (s := 188474832) (p := 599) (r := 1) (by decide) h278 (fun _ => h139)
  have h280 := split_prime (n := 94471839) (s := 188474832) (p := 597) (r := 1) (by decide) h279 (fun hp => False.elim ((by decide : ¬ Nat.Prime 597) hp))
  have h281 := split_prime (n := 94471839) (s := 188474832) (p := 595) (r := 1) (by decide) h280 (fun hp => False.elim ((by decide : ¬ Nat.Prime 595) hp))
  have h282 := split_prime (n := 94471839) (s := 188474832) (p := 593) (r := 1) (by decide) h281 (fun _ => h138)
  have h283 := split_prime (n := 94471839) (s := 188474832) (p := 591) (r := 1) (by decide) h282 (fun hp => False.elim ((by decide : ¬ Nat.Prime 591) hp))
  have h284 := split_prime (n := 94471839) (s := 188474832) (p := 589) (r := 1) (by decide) h283 (fun hp => False.elim ((by decide : ¬ Nat.Prime 589) hp))
  have h285 := split_prime (n := 94471839) (s := 188474832) (p := 587) (r := 1) (by decide) h284 (fun _ => h137)
  have h286 := split_prime (n := 94471839) (s := 188474832) (p := 585) (r := 1) (by decide) h285 (fun hp => False.elim ((by decide : ¬ Nat.Prime 585) hp))
  have h287 := split_prime (n := 94471839) (s := 188474832) (p := 583) (r := 1) (by decide) h286 (fun hp => False.elim ((by decide : ¬ Nat.Prime 583) hp))
  have h288 := split_prime (n := 94471839) (s := 188474832) (p := 581) (r := 1) (by decide) h287 (fun hp => False.elim ((by decide : ¬ Nat.Prime 581) hp))
  have h289 := split_prime (n := 94471839) (s := 188474832) (p := 579) (r := 1) (by decide) h288 (fun hp => False.elim ((by decide : ¬ Nat.Prime 579) hp))
  have h290 := split_prime (n := 94471839) (s := 188474832) (p := 577) (r := 1) (by decide) h289 (fun _ => h136)
  have h291 := split_prime (n := 94471839) (s := 188474832) (p := 575) (r := 1) (by decide) h290 (fun hp => False.elim ((by decide : ¬ Nat.Prime 575) hp))
  have h292 := split_prime (n := 94471839) (s := 188474832) (p := 573) (r := 1) (by decide) h291 (fun hp => False.elim ((by decide : ¬ Nat.Prime 573) hp))
  have h293 := split_prime (n := 94471839) (s := 188474832) (p := 571) (r := 1) (by decide) h292 (fun _ => h135)
  have h294 := split_prime (n := 94471839) (s := 188474832) (p := 569) (r := 1) (by decide) h293 (fun _ => h134)
  have h295 := split_prime (n := 94471839) (s := 188474832) (p := 567) (r := 1) (by decide) h294 (fun hp => False.elim ((by decide : ¬ Nat.Prime 567) hp))
  have h296 := split_prime (n := 94471839) (s := 188474832) (p := 565) (r := 1) (by decide) h295 (fun hp => False.elim ((by decide : ¬ Nat.Prime 565) hp))
  have h297 := split_prime (n := 94471839) (s := 188474832) (p := 563) (r := 1) (by decide) h296 (fun _ => h133)
  have h298 := split_prime (n := 94471839) (s := 188474832) (p := 561) (r := 1) (by decide) h297 (fun hp => False.elim ((by decide : ¬ Nat.Prime 561) hp))
  have h299 := split_prime (n := 94471839) (s := 188474832) (p := 559) (r := 1) (by decide) h298 (fun hp => False.elim ((by decide : ¬ Nat.Prime 559) hp))
  have h300 := split_prime (n := 94471839) (s := 188474832) (p := 557) (r := 1) (by decide) h299 (fun _ => h132)
  have h301 := split_prime (n := 94471839) (s := 188474832) (p := 555) (r := 1) (by decide) h300 (fun hp => False.elim ((by decide : ¬ Nat.Prime 555) hp))
  have h302 := split_prime (n := 94471839) (s := 188474832) (p := 553) (r := 1) (by decide) h301 (fun hp => False.elim ((by decide : ¬ Nat.Prime 553) hp))
  have h303 := split_prime (n := 94471839) (s := 188474832) (p := 551) (r := 1) (by decide) h302 (fun hp => False.elim ((by decide : ¬ Nat.Prime 551) hp))
  have h304 := split_prime (n := 94471839) (s := 188474832) (p := 549) (r := 1) (by decide) h303 (fun hp => False.elim ((by decide : ¬ Nat.Prime 549) hp))
  have h305 := split_prime (n := 94471839) (s := 188474832) (p := 547) (r := 1) (by decide) h304 (fun _ => h131)
  have h306 := split_prime (n := 94471839) (s := 188474832) (p := 545) (r := 1) (by decide) h305 (fun hp => False.elim ((by decide : ¬ Nat.Prime 545) hp))
  have h307 := split_prime (n := 94471839) (s := 188474832) (p := 543) (r := 1) (by decide) h306 (fun hp => False.elim ((by decide : ¬ Nat.Prime 543) hp))
  have h308 := split_prime (n := 94471839) (s := 188474832) (p := 541) (r := 1) (by decide) h307 (fun _ => h130)
  have h309 := split_prime (n := 94471839) (s := 188474832) (p := 539) (r := 1) (by decide) h308 (fun hp => False.elim ((by decide : ¬ Nat.Prime 539) hp))
  have h310 := split_prime (n := 94471839) (s := 188474832) (p := 537) (r := 1) (by decide) h309 (fun hp => False.elim ((by decide : ¬ Nat.Prime 537) hp))
  have h311 := split_prime (n := 94471839) (s := 188474832) (p := 535) (r := 1) (by decide) h310 (fun hp => False.elim ((by decide : ¬ Nat.Prime 535) hp))
  have h312 := split_prime (n := 94471839) (s := 188474832) (p := 533) (r := 1) (by decide) h311 (fun hp => False.elim ((by decide : ¬ Nat.Prime 533) hp))
  have h313 := split_prime (n := 94471839) (s := 188474832) (p := 531) (r := 1) (by decide) h312 (fun hp => False.elim ((by decide : ¬ Nat.Prime 531) hp))
  have h314 := split_prime (n := 94471839) (s := 188474832) (p := 529) (r := 1) (by decide) h313 (fun hp => False.elim ((by decide : ¬ Nat.Prime 529) hp))
  have h315 := split_prime (n := 94471839) (s := 188474832) (p := 527) (r := 1) (by decide) h314 (fun hp => False.elim ((by decide : ¬ Nat.Prime 527) hp))
  have h316 := split_prime (n := 94471839) (s := 188474832) (p := 525) (r := 1) (by decide) h315 (fun hp => False.elim ((by decide : ¬ Nat.Prime 525) hp))
  have h317 := split_prime (n := 94471839) (s := 188474832) (p := 523) (r := 1) (by decide) h316 (fun _ => h129)
  have h318 := split_prime (n := 94471839) (s := 188474832) (p := 521) (r := 1) (by decide) h317 (fun _ => h128)
  have h319 := split_prime (n := 94471839) (s := 188474832) (p := 519) (r := 1) (by decide) h318 (fun hp => False.elim ((by decide : ¬ Nat.Prime 519) hp))
  have h320 := split_prime (n := 94471839) (s := 188474832) (p := 517) (r := 1) (by decide) h319 (fun hp => False.elim ((by decide : ¬ Nat.Prime 517) hp))
  have h321 := split_prime (n := 94471839) (s := 188474832) (p := 515) (r := 1) (by decide) h320 (fun hp => False.elim ((by decide : ¬ Nat.Prime 515) hp))
  have h322 := split_prime (n := 94471839) (s := 188474832) (p := 513) (r := 1) (by decide) h321 (fun hp => False.elim ((by decide : ¬ Nat.Prime 513) hp))
  have h323 := split_prime (n := 94471839) (s := 188474832) (p := 511) (r := 1) (by decide) h322 (fun hp => False.elim ((by decide : ¬ Nat.Prime 511) hp))
  have h324 := split_prime (n := 94471839) (s := 188474832) (p := 509) (r := 1) (by decide) h323 (fun _ => h127)
  have h325 := split_prime (n := 94471839) (s := 188474832) (p := 507) (r := 1) (by decide) h324 (fun hp => False.elim ((by decide : ¬ Nat.Prime 507) hp))
  have h326 := split_prime (n := 94471839) (s := 188474832) (p := 505) (r := 1) (by decide) h325 (fun hp => False.elim ((by decide : ¬ Nat.Prime 505) hp))
  have h327 := split_prime (n := 94471839) (s := 188474832) (p := 503) (r := 1) (by decide) h326 (fun _ => h126)
  have h328 := split_prime (n := 94471839) (s := 188474832) (p := 501) (r := 1) (by decide) h327 (fun hp => False.elim ((by decide : ¬ Nat.Prime 501) hp))
  have h329 := split_prime (n := 94471839) (s := 188474832) (p := 499) (r := 1) (by decide) h328 (fun _ => h125)
  have h330 := split_prime (n := 94471839) (s := 188474832) (p := 497) (r := 1) (by decide) h329 (fun hp => False.elim ((by decide : ¬ Nat.Prime 497) hp))
  have h331 := split_prime (n := 94471839) (s := 188474832) (p := 495) (r := 1) (by decide) h330 (fun hp => False.elim ((by decide : ¬ Nat.Prime 495) hp))
  have h332 := split_prime (n := 94471839) (s := 188474832) (p := 493) (r := 1) (by decide) h331 (fun hp => False.elim ((by decide : ¬ Nat.Prime 493) hp))
  have h333 := split_prime (n := 94471839) (s := 188474832) (p := 491) (r := 1) (by decide) h332 (fun _ => h124)
  have h334 := split_prime (n := 94471839) (s := 188474832) (p := 489) (r := 1) (by decide) h333 (fun hp => False.elim ((by decide : ¬ Nat.Prime 489) hp))
  have h335 := split_prime (n := 94471839) (s := 188474832) (p := 487) (r := 1) (by decide) h334 (fun _ => h123)
  have h336 := split_prime (n := 94471839) (s := 188474832) (p := 485) (r := 1) (by decide) h335 (fun hp => False.elim ((by decide : ¬ Nat.Prime 485) hp))
  have h337 := split_prime (n := 94471839) (s := 188474832) (p := 483) (r := 1) (by decide) h336 (fun hp => False.elim ((by decide : ¬ Nat.Prime 483) hp))
  have h338 := split_prime (n := 94471839) (s := 188474832) (p := 481) (r := 1) (by decide) h337 (fun hp => False.elim ((by decide : ¬ Nat.Prime 481) hp))
  have h339 := split_prime (n := 94471839) (s := 188474832) (p := 479) (r := 1) (by decide) h338 (fun _ => h122)
  have h340 := split_prime (n := 94471839) (s := 188474832) (p := 477) (r := 1) (by decide) h339 (fun hp => False.elim ((by decide : ¬ Nat.Prime 477) hp))
  have h341 := split_prime (n := 94471839) (s := 188474832) (p := 475) (r := 1) (by decide) h340 (fun hp => False.elim ((by decide : ¬ Nat.Prime 475) hp))
  have h342 := split_prime (n := 94471839) (s := 188474832) (p := 473) (r := 1) (by decide) h341 (fun hp => False.elim ((by decide : ¬ Nat.Prime 473) hp))
  have h343 := split_prime (n := 94471839) (s := 188474832) (p := 471) (r := 1) (by decide) h342 (fun hp => False.elim ((by decide : ¬ Nat.Prime 471) hp))
  have h344 := split_prime (n := 94471839) (s := 188474832) (p := 469) (r := 1) (by decide) h343 (fun hp => False.elim ((by decide : ¬ Nat.Prime 469) hp))
  have h345 := split_prime (n := 94471839) (s := 188474832) (p := 467) (r := 1) (by decide) h344 (fun _ => h121)
  have h346 := split_prime (n := 94471839) (s := 188474832) (p := 465) (r := 1) (by decide) h345 (fun hp => False.elim ((by decide : ¬ Nat.Prime 465) hp))
  have h347 := split_prime (n := 94471839) (s := 188474832) (p := 463) (r := 1) (by decide) h346 (fun _ => h120)
  have h348 := split_prime (n := 94471839) (s := 188474832) (p := 461) (r := 1) (by decide) h347 (fun _ => h119)
  have h349 := split_prime (n := 94471839) (s := 188474832) (p := 459) (r := 1) (by decide) h348 (fun hp => False.elim ((by decide : ¬ Nat.Prime 459) hp))
  have h350 := split_prime (n := 94471839) (s := 188474832) (p := 457) (r := 1) (by decide) h349 (fun _ => h118)
  have h351 := split_prime (n := 94471839) (s := 188474832) (p := 455) (r := 1) (by decide) h350 (fun hp => False.elim ((by decide : ¬ Nat.Prime 455) hp))
  have h352 := split_prime (n := 94471839) (s := 188474832) (p := 453) (r := 1) (by decide) h351 (fun hp => False.elim ((by decide : ¬ Nat.Prime 453) hp))
  have h353 := split_prime (n := 94471839) (s := 188474832) (p := 451) (r := 1) (by decide) h352 (fun hp => False.elim ((by decide : ¬ Nat.Prime 451) hp))
  have h354 := split_prime (n := 94471839) (s := 188474832) (p := 449) (r := 1) (by decide) h353 (fun _ => h117)
  have h355 := split_prime (n := 94471839) (s := 188474832) (p := 447) (r := 1) (by decide) h354 (fun hp => False.elim ((by decide : ¬ Nat.Prime 447) hp))
  have h356 := split_prime (n := 94471839) (s := 188474832) (p := 445) (r := 1) (by decide) h355 (fun hp => False.elim ((by decide : ¬ Nat.Prime 445) hp))
  have h357 := split_prime (n := 94471839) (s := 188474832) (p := 443) (r := 1) (by decide) h356 (fun _ => h116)
  have h358 := split_prime (n := 94471839) (s := 188474832) (p := 441) (r := 1) (by decide) h357 (fun hp => False.elim ((by decide : ¬ Nat.Prime 441) hp))
  have h359 := split_prime (n := 94471839) (s := 188474832) (p := 439) (r := 1) (by decide) h358 (fun _ => h115)
  have h360 := split_prime (n := 94471839) (s := 188474832) (p := 437) (r := 1) (by decide) h359 (fun hp => False.elim ((by decide : ¬ Nat.Prime 437) hp))
  have h361 := split_prime (n := 94471839) (s := 188474832) (p := 435) (r := 1) (by decide) h360 (fun hp => False.elim ((by decide : ¬ Nat.Prime 435) hp))
  have h362 := split_prime (n := 94471839) (s := 188474832) (p := 433) (r := 1) (by decide) h361 (fun _ => h114)
  have h363 := split_prime (n := 94471839) (s := 188474832) (p := 431) (r := 1) (by decide) h362 (fun _ => h113)
  have h364 := split_prime (n := 94471839) (s := 188474832) (p := 429) (r := 1) (by decide) h363 (fun hp => False.elim ((by decide : ¬ Nat.Prime 429) hp))
  have h365 := split_prime (n := 94471839) (s := 188474832) (p := 427) (r := 1) (by decide) h364 (fun hp => False.elim ((by decide : ¬ Nat.Prime 427) hp))
  have h366 := split_prime (n := 94471839) (s := 188474832) (p := 425) (r := 1) (by decide) h365 (fun hp => False.elim ((by decide : ¬ Nat.Prime 425) hp))
  have h367 := split_prime (n := 94471839) (s := 188474832) (p := 423) (r := 1) (by decide) h366 (fun hp => False.elim ((by decide : ¬ Nat.Prime 423) hp))
  have h368 := split_prime (n := 94471839) (s := 188474832) (p := 421) (r := 1) (by decide) h367 (fun _ => h112)
  have h369 := split_prime (n := 94471839) (s := 188474832) (p := 419) (r := 1) (by decide) h368 (fun _ => h111)
  have h370 := split_prime (n := 94471839) (s := 188474832) (p := 417) (r := 1) (by decide) h369 (fun hp => False.elim ((by decide : ¬ Nat.Prime 417) hp))
  have h371 := split_prime (n := 94471839) (s := 188474832) (p := 415) (r := 1) (by decide) h370 (fun hp => False.elim ((by decide : ¬ Nat.Prime 415) hp))
  have h372 := split_prime (n := 94471839) (s := 188474832) (p := 413) (r := 1) (by decide) h371 (fun hp => False.elim ((by decide : ¬ Nat.Prime 413) hp))
  have h373 := split_prime (n := 94471839) (s := 188474832) (p := 411) (r := 1) (by decide) h372 (fun hp => False.elim ((by decide : ¬ Nat.Prime 411) hp))
  have h374 := split_prime (n := 94471839) (s := 188474832) (p := 409) (r := 1) (by decide) h373 (fun _ => h110)
  have h375 := split_prime (n := 94471839) (s := 188474832) (p := 407) (r := 1) (by decide) h374 (fun hp => False.elim ((by decide : ¬ Nat.Prime 407) hp))
  have h376 := split_prime (n := 94471839) (s := 188474832) (p := 405) (r := 1) (by decide) h375 (fun hp => False.elim ((by decide : ¬ Nat.Prime 405) hp))
  have h377 := split_prime (n := 94471839) (s := 188474832) (p := 403) (r := 1) (by decide) h376 (fun hp => False.elim ((by decide : ¬ Nat.Prime 403) hp))
  have h378 := split_jump (n := 94471839) (s := 188474832) (p := 19) (B := 401) (r := 1) (by decide) (by decide) h377
  have h379 := power 5557167 10470824 17 2 2 (by decide +kernel)
  have h380 := split_power (n := 5557167) (s := 10470824) (p := 17) (e := 1) (r := 2) h378 h379
  have h381 := power 105586173 209416480 127 1 1 (by decide +kernel)
  have h382 := scan 105586173 209416480 129 2 (by decide +kernel)
  have h383 := split_prime (n := 105586173) (s := 209416480) (p := 127) (r := 1) (by decide) h382 (fun _ => h381)
  have h384 := split_prime (n := 105586173) (s := 209416480) (p := 125) (r := 1) (by decide) h383 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h385 := split_prime (n := 105586173) (s := 209416480) (p := 123) (r := 1) (by decide) h384 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h386 := split_prime (n := 105586173) (s := 209416480) (p := 121) (r := 1) (by decide) h385 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h387 := split_jump (n := 105586173) (s := 209416480) (p := 21) (B := 119) (r := 1) (by decide) (by decide) h386
  have h388 := power 5557167 10470824 19 2 2 (by decide +kernel)
  have h389 := split_power (n := 5557167) (s := 10470824) (p := 19) (e := 1) (r := 2) h387 h388
  have h390 := scan 127814841 251299776 25 2 (by decide +kernel)
  have h391 := power 5557167 10470824 23 2 2 (by decide +kernel)
  have h392 := split_power (n := 5557167) (s := 10470824) (p := 23) (e := 1) (r := 2) h390 h391
  have h393 := scan 161157843 314124720 31 2 (by decide +kernel)
  have h394 := power 5557167 10470824 29 2 2 (by decide +kernel)
  have h395 := split_power (n := 5557167) (s := 10470824) (p := 29) (e := 1) (r := 2) h393 h394
  have h396 := power 5557167 10470824 31 1 2 (by decide +kernel)
  have h397 := scan 5557167 10470824 33 3 (by decide +kernel)
  have h398 := split_prime (n := 5557167) (s := 10470824) (p := 31) (r := 2) (by decide) h397 (fun _ => h396)
  have h399 := split_prime (n := 5557167) (s := 10470824) (p := 29) (r := 2) (by decide) h398 (fun _ => h395)
  have h400 := split_prime (n := 5557167) (s := 10470824) (p := 27) (r := 2) (by decide) h399 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h401 := split_prime (n := 5557167) (s := 10470824) (p := 25) (r := 2) (by decide) h400 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h402 := split_prime (n := 5557167) (s := 10470824) (p := 23) (r := 2) (by decide) h401 (fun _ => h392)
  have h403 := split_prime (n := 5557167) (s := 10470824) (p := 21) (r := 2) (by decide) h402 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h404 := split_prime (n := 5557167) (s := 10470824) (p := 19) (r := 2) (by decide) h403 (fun _ => h389)
  have h405 := split_prime (n := 5557167) (s := 10470824) (p := 17) (r := 2) (by decide) h404 (fun _ => h380)
  have h406 := split_jump (n := 5557167) (s := 10470824) (p := 13) (B := 15) (r := 2) (by decide) (by decide) h405
  have h407 := power 61128837 115257792 17 1 2 (by decide +kernel)
  have h408 := power 1161447903 2305155840 131 1 1 (by decide +kernel)
  have h409 := power 1161447903 2305155840 137 1 1 (by decide +kernel)
  have h410 := power 1161447903 2305155840 139 1 1 (by decide +kernel)
  have h411 := power 1161447903 2305155840 149 1 1 (by decide +kernel)
  have h412 := power 1161447903 2305155840 151 1 1 (by decide +kernel)
  have h413 := power 1161447903 2305155840 157 1 1 (by decide +kernel)
  have h414 := scan 1161447903 2305155840 159 2 (by decide +kernel)
  have h415 := split_prime (n := 1161447903) (s := 2305155840) (p := 157) (r := 1) (by decide) h414 (fun _ => h413)
  have h416 := split_prime (n := 1161447903) (s := 2305155840) (p := 155) (r := 1) (by decide) h415 (fun hp => False.elim ((by decide : ¬ Nat.Prime 155) hp))
  have h417 := split_prime (n := 1161447903) (s := 2305155840) (p := 153) (r := 1) (by decide) h416 (fun hp => False.elim ((by decide : ¬ Nat.Prime 153) hp))
  have h418 := split_prime (n := 1161447903) (s := 2305155840) (p := 151) (r := 1) (by decide) h417 (fun _ => h412)
  have h419 := split_prime (n := 1161447903) (s := 2305155840) (p := 149) (r := 1) (by decide) h418 (fun _ => h411)
  have h420 := split_prime (n := 1161447903) (s := 2305155840) (p := 147) (r := 1) (by decide) h419 (fun hp => False.elim ((by decide : ¬ Nat.Prime 147) hp))
  have h421 := split_prime (n := 1161447903) (s := 2305155840) (p := 145) (r := 1) (by decide) h420 (fun hp => False.elim ((by decide : ¬ Nat.Prime 145) hp))
  have h422 := split_prime (n := 1161447903) (s := 2305155840) (p := 143) (r := 1) (by decide) h421 (fun hp => False.elim ((by decide : ¬ Nat.Prime 143) hp))
  have h423 := split_prime (n := 1161447903) (s := 2305155840) (p := 141) (r := 1) (by decide) h422 (fun hp => False.elim ((by decide : ¬ Nat.Prime 141) hp))
  have h424 := split_prime (n := 1161447903) (s := 2305155840) (p := 139) (r := 1) (by decide) h423 (fun _ => h410)
  have h425 := split_prime (n := 1161447903) (s := 2305155840) (p := 137) (r := 1) (by decide) h424 (fun _ => h409)
  have h426 := split_prime (n := 1161447903) (s := 2305155840) (p := 135) (r := 1) (by decide) h425 (fun hp => False.elim ((by decide : ¬ Nat.Prime 135) hp))
  have h427 := split_prime (n := 1161447903) (s := 2305155840) (p := 133) (r := 1) (by decide) h426 (fun hp => False.elim ((by decide : ¬ Nat.Prime 133) hp))
  have h428 := split_prime (n := 1161447903) (s := 2305155840) (p := 131) (r := 1) (by decide) h427 (fun _ => h408)
  have h429 := split_jump (n := 1161447903) (s := 2305155840) (p := 21) (B := 129) (r := 1) (by decide) (by decide) h428
  have h430 := power 61128837 115257792 19 2 2 (by decide +kernel)
  have h431 := split_power (n := 61128837) (s := 115257792) (p := 19) (e := 1) (r := 2) h429 h430
  have h432 := power 61128837 115257792 23 1 2 (by decide +kernel)
  have h433 := power 61128837 115257792 29 1 2 (by decide +kernel)
  have h434 := power 61128837 115257792 31 1 2 (by decide +kernel)
  have h435 := scan 61128837 115257792 33 3 (by decide +kernel)
  have h436 := split_prime (n := 61128837) (s := 115257792) (p := 31) (r := 2) (by decide) h435 (fun _ => h434)
  have h437 := split_prime (n := 61128837) (s := 115257792) (p := 29) (r := 2) (by decide) h436 (fun _ => h433)
  have h438 := split_prime (n := 61128837) (s := 115257792) (p := 27) (r := 2) (by decide) h437 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h439 := split_prime (n := 61128837) (s := 115257792) (p := 25) (r := 2) (by decide) h438 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h440 := split_prime (n := 61128837) (s := 115257792) (p := 23) (r := 2) (by decide) h439 (fun _ => h432)
  have h441 := split_prime (n := 61128837) (s := 115257792) (p := 21) (r := 2) (by decide) h440 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h442 := split_prime (n := 61128837) (s := 115257792) (p := 19) (r := 2) (by decide) h441 (fun _ => h431)
  have h443 := split_prime (n := 61128837) (s := 115257792) (p := 17) (r := 2) (by decide) h442 (fun _ => h407)
  have h444 := split_jump (n := 61128837) (s := 115257792) (p := 13) (B := 15) (r := 2) (by decide) (by decide) h443
  have h445 := power 672417207 1267914440 17 1 2 (by decide +kernel)
  have h446 := power 672417207 1267914440 19 1 2 (by decide +kernel)
  have h447 := power 672417207 1267914440 23 1 2 (by decide +kernel)
  have h448 := power 672417207 1267914440 29 1 2 (by decide +kernel)
  have h449 := scan 672417207 1267914440 31 3 (by decide +kernel)
  have h450 := split_prime (n := 672417207) (s := 1267914440) (p := 29) (r := 2) (by decide) h449 (fun _ => h448)
  have h451 := split_prime (n := 672417207) (s := 1267914440) (p := 27) (r := 2) (by decide) h450 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h452 := split_prime (n := 672417207) (s := 1267914440) (p := 25) (r := 2) (by decide) h451 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h453 := split_prime (n := 672417207) (s := 1267914440) (p := 23) (r := 2) (by decide) h452 (fun _ => h447)
  have h454 := split_prime (n := 672417207) (s := 1267914440) (p := 21) (r := 2) (by decide) h453 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h455 := split_prime (n := 672417207) (s := 1267914440) (p := 19) (r := 2) (by decide) h454 (fun _ => h446)
  have h456 := split_prime (n := 672417207) (s := 1267914440) (p := 17) (r := 2) (by decide) h455 (fun _ => h445)
  have h457 := split_jump (n := 672417207) (s := 1267914440) (p := 13) (B := 15) (r := 2) (by decide) (by decide) h456
  have h458 := power 45927 78728 11 5 3 (by decide +kernel)
  have h459 := split_power (n := 45927) (s := 78728) (p := 11) (e := 4) (r := 3) h457 h458
  have h460 := split_power (n := 45927) (s := 78728) (p := 11) (e := 3) (r := 3) h444 h459
  have h461 := split_power (n := 45927) (s := 78728) (p := 11) (e := 2) (r := 3) h406 h460
  have h462 := split_power (n := 45927) (s := 78728) (p := 11) (e := 1) (r := 3) h109 h461
  have h463 := power 597051 1102192 17 1 2 (by decide +kernel)
  have h464 := power 597051 1102192 19 1 2 (by decide +kernel)
  have h465 := scan 597051 1102192 21 3 (by decide +kernel)
  have h466 := split_prime (n := 597051) (s := 1102192) (p := 19) (r := 2) (by decide) h465 (fun _ => h464)
  have h467 := split_prime (n := 597051) (s := 1102192) (p := 17) (r := 2) (by decide) h466 (fun _ => h463)
  have h468 := split_prime (n := 597051) (s := 1102192) (p := 15) (r := 2) (by decide) h467 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h469 := power 7761663 14407224 17 1 2 (by decide +kernel)
  have h470 := power 7761663 14407224 19 1 2 (by decide +kernel)
  have h471 := power 7761663 14407224 23 1 2 (by decide +kernel)
  have h472 := scan 7761663 14407224 25 3 (by decide +kernel)
  have h473 := split_prime (n := 7761663) (s := 14407224) (p := 23) (r := 2) (by decide) h472 (fun _ => h471)
  have h474 := split_prime (n := 7761663) (s := 14407224) (p := 21) (r := 2) (by decide) h473 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h475 := split_prime (n := 7761663) (s := 14407224) (p := 19) (r := 2) (by decide) h474 (fun _ => h470)
  have h476 := split_prime (n := 7761663) (s := 14407224) (p := 17) (r := 2) (by decide) h475 (fun _ => h469)
  have h477 := split_prime (n := 7761663) (s := 14407224) (p := 15) (r := 2) (by decide) h476 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h478 := scan 100901619 187372640 15 3 (by decide +kernel)
  have h479 := power 1311721047 2435923048 17 1 2 (by decide +kernel)
  have h480 := scan 1311721047 2435923048 19 3 (by decide +kernel)
  have h481 := split_prime (n := 1311721047) (s := 2435923048) (p := 17) (r := 2) (by decide) h480 (fun _ => h479)
  have h482 := split_prime (n := 1311721047) (s := 2435923048) (p := 15) (r := 2) (by decide) h481 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h483 := power 45927 78728 13 5 3 (by decide +kernel)
  have h484 := split_power (n := 45927) (s := 78728) (p := 13) (e := 4) (r := 3) h482 h483
  have h485 := split_power (n := 45927) (s := 78728) (p := 13) (e := 3) (r := 3) h478 h484
  have h486 := split_power (n := 45927) (s := 78728) (p := 13) (e := 2) (r := 3) h477 h485
  have h487 := split_power (n := 45927) (s := 78728) (p := 13) (e := 1) (r := 3) h468 h486
  have h488 := power 780759 1417104 19 1 2 (by decide +kernel)
  have h489 := scan 780759 1417104 21 3 (by decide +kernel)
  have h490 := split_prime (n := 780759) (s := 1417104) (p := 19) (r := 2) (by decide) h489 (fun _ => h488)
  have h491 := power 13272903 24169496 19 1 2 (by decide +kernel)
  have h492 := scan 13272903 24169496 21 3 (by decide +kernel)
  have h493 := split_prime (n := 13272903) (s := 24169496) (p := 19) (r := 2) (by decide) h492 (fun _ => h491)
  have h494 := power 45927 78728 17 3 3 (by decide +kernel)
  have h495 := split_power (n := 45927) (s := 78728) (p := 17) (e := 2) (r := 3) h493 h494
  have h496 := split_power (n := 45927) (s := 78728) (p := 17) (e := 1) (r := 3) h490 h495
  have h497 := scan 45927 78728 19 4 (by decide +kernel)
  have h498 := split_prime (n := 45927) (s := 78728) (p := 17) (r := 3) (by decide) h497 (fun _ => h496)
  have h499 := split_prime (n := 45927) (s := 78728) (p := 15) (r := 3) (by decide) h498 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h500 := split_prime (n := 45927) (s := 78728) (p := 13) (r := 3) (by decide) h499 (fun _ => h487)
  have h501 := split_prime (n := 45927) (s := 78728) (p := 11) (r := 3) (by decide) h500 (fun _ => h462)
  have h502 := split_prime (n := 45927) (s := 78728) (p := 9) (r := 3) (by decide) h501 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  exact h502

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem multipleSevens : (State.power 6561 9841 7 2 4).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := power 81336717 161549856 149 1 1 (by decide +kernel)
  have h2 := power 81336717 161549856 151 1 1 (by decide +kernel)
  have h3 := power 81336717 161549856 157 1 1 (by decide +kernel)
  have h4 := power 81336717 161549856 163 1 1 (by decide +kernel)
  have h5 := power 81336717 161549856 167 1 1 (by decide +kernel)
  have h6 := power 81336717 161549856 173 1 1 (by decide +kernel)
  have h7 := power 81336717 161549856 179 1 1 (by decide +kernel)
  have h8 := power 81336717 161549856 181 1 1 (by decide +kernel)
  have h9 := power 81336717 161549856 191 1 1 (by decide +kernel)
  have h10 := power 81336717 161549856 193 1 1 (by decide +kernel)
  have h11 := power 81336717 161549856 197 1 1 (by decide +kernel)
  have h12 := power 81336717 161549856 199 1 1 (by decide +kernel)
  have h13 := power 81336717 161549856 211 1 1 (by decide +kernel)
  have h14 := scan 81336717 161549856 213 2 (by decide +kernel)
  have h15 := split_prime (n := 81336717) (s := 161549856) (p := 211) (r := 1) (by decide) h14 (fun _ => h13)
  have h16 := split_prime (n := 81336717) (s := 161549856) (p := 209) (r := 1) (by decide) h15 (fun hp => False.elim ((by decide : ¬ Nat.Prime 209) hp))
  have h17 := split_prime (n := 81336717) (s := 161549856) (p := 207) (r := 1) (by decide) h16 (fun hp => False.elim ((by decide : ¬ Nat.Prime 207) hp))
  have h18 := split_prime (n := 81336717) (s := 161549856) (p := 205) (r := 1) (by decide) h17 (fun hp => False.elim ((by decide : ¬ Nat.Prime 205) hp))
  have h19 := split_prime (n := 81336717) (s := 161549856) (p := 203) (r := 1) (by decide) h18 (fun hp => False.elim ((by decide : ¬ Nat.Prime 203) hp))
  have h20 := split_prime (n := 81336717) (s := 161549856) (p := 201) (r := 1) (by decide) h19 (fun hp => False.elim ((by decide : ¬ Nat.Prime 201) hp))
  have h21 := split_prime (n := 81336717) (s := 161549856) (p := 199) (r := 1) (by decide) h20 (fun _ => h12)
  have h22 := split_prime (n := 81336717) (s := 161549856) (p := 197) (r := 1) (by decide) h21 (fun _ => h11)
  have h23 := split_prime (n := 81336717) (s := 161549856) (p := 195) (r := 1) (by decide) h22 (fun hp => False.elim ((by decide : ¬ Nat.Prime 195) hp))
  have h24 := split_prime (n := 81336717) (s := 161549856) (p := 193) (r := 1) (by decide) h23 (fun _ => h10)
  have h25 := split_prime (n := 81336717) (s := 161549856) (p := 191) (r := 1) (by decide) h24 (fun _ => h9)
  have h26 := split_prime (n := 81336717) (s := 161549856) (p := 189) (r := 1) (by decide) h25 (fun hp => False.elim ((by decide : ¬ Nat.Prime 189) hp))
  have h27 := split_prime (n := 81336717) (s := 161549856) (p := 187) (r := 1) (by decide) h26 (fun hp => False.elim ((by decide : ¬ Nat.Prime 187) hp))
  have h28 := split_prime (n := 81336717) (s := 161549856) (p := 185) (r := 1) (by decide) h27 (fun hp => False.elim ((by decide : ¬ Nat.Prime 185) hp))
  have h29 := split_prime (n := 81336717) (s := 161549856) (p := 183) (r := 1) (by decide) h28 (fun hp => False.elim ((by decide : ¬ Nat.Prime 183) hp))
  have h30 := split_prime (n := 81336717) (s := 161549856) (p := 181) (r := 1) (by decide) h29 (fun _ => h8)
  have h31 := split_prime (n := 81336717) (s := 161549856) (p := 179) (r := 1) (by decide) h30 (fun _ => h7)
  have h32 := split_prime (n := 81336717) (s := 161549856) (p := 177) (r := 1) (by decide) h31 (fun hp => False.elim ((by decide : ¬ Nat.Prime 177) hp))
  have h33 := split_prime (n := 81336717) (s := 161549856) (p := 175) (r := 1) (by decide) h32 (fun hp => False.elim ((by decide : ¬ Nat.Prime 175) hp))
  have h34 := split_prime (n := 81336717) (s := 161549856) (p := 173) (r := 1) (by decide) h33 (fun _ => h6)
  have h35 := split_prime (n := 81336717) (s := 161549856) (p := 171) (r := 1) (by decide) h34 (fun hp => False.elim ((by decide : ¬ Nat.Prime 171) hp))
  have h36 := split_prime (n := 81336717) (s := 161549856) (p := 169) (r := 1) (by decide) h35 (fun hp => False.elim ((by decide : ¬ Nat.Prime 169) hp))
  have h37 := split_prime (n := 81336717) (s := 161549856) (p := 167) (r := 1) (by decide) h36 (fun _ => h5)
  have h38 := split_prime (n := 81336717) (s := 161549856) (p := 165) (r := 1) (by decide) h37 (fun hp => False.elim ((by decide : ¬ Nat.Prime 165) hp))
  have h39 := split_prime (n := 81336717) (s := 161549856) (p := 163) (r := 1) (by decide) h38 (fun _ => h4)
  have h40 := split_prime (n := 81336717) (s := 161549856) (p := 161) (r := 1) (by decide) h39 (fun hp => False.elim ((by decide : ¬ Nat.Prime 161) hp))
  have h41 := split_prime (n := 81336717) (s := 161549856) (p := 159) (r := 1) (by decide) h40 (fun hp => False.elim ((by decide : ¬ Nat.Prime 159) hp))
  have h42 := split_prime (n := 81336717) (s := 161549856) (p := 157) (r := 1) (by decide) h41 (fun _ => h3)
  have h43 := split_prime (n := 81336717) (s := 161549856) (p := 155) (r := 1) (by decide) h42 (fun hp => False.elim ((by decide : ¬ Nat.Prime 155) hp))
  have h44 := split_prime (n := 81336717) (s := 161549856) (p := 153) (r := 1) (by decide) h43 (fun hp => False.elim ((by decide : ¬ Nat.Prime 153) hp))
  have h45 := split_prime (n := 81336717) (s := 161549856) (p := 151) (r := 1) (by decide) h44 (fun _ => h2)
  have h46 := split_prime (n := 81336717) (s := 161549856) (p := 149) (r := 1) (by decide) h45 (fun _ => h1)
  have h47 := split_prime (n := 81336717) (s := 161549856) (p := 147) (r := 1) (by decide) h46 (fun hp => False.elim ((by decide : ¬ Nat.Prime 147) hp))
  have h48 := split_prime (n := 81336717) (s := 161549856) (p := 145) (r := 1) (by decide) h47 (fun hp => False.elim ((by decide : ¬ Nat.Prime 145) hp))
  have h49 := split_jump (n := 81336717) (s := 161549856) (p := 25) (B := 143) (r := 1) (by decide) (by decide) h48
  have h50 := power 3536379 6731244 23 2 2 (by decide +kernel)
  have h51 := split_power (n := 3536379) (s := 6731244) (p := 23) (e := 1) (r := 2) h49 h50
  have h52 := scan 102554991 201937320 31 2 (by decide +kernel)
  have h53 := power 3536379 6731244 29 2 2 (by decide +kernel)
  have h54 := split_power (n := 3536379) (s := 6731244) (p := 29) (e := 1) (r := 2) h52 h53
  have h55 := scan 109627749 215399808 33 2 (by decide +kernel)
  have h56 := power 3536379 6731244 31 2 2 (by decide +kernel)
  have h57 := split_power (n := 3536379) (s := 6731244) (p := 31) (e := 1) (r := 2) h55 h56
  have h58 := power 3536379 6731244 37 1 2 (by decide +kernel)
  have h59 := power 3536379 6731244 41 1 2 (by decide +kernel)
  have h60 := scan 3536379 6731244 43 3 (by decide +kernel)
  have h61 := split_prime (n := 3536379) (s := 6731244) (p := 41) (r := 2) (by decide) h60 (fun _ => h59)
  have h62 := split_prime (n := 3536379) (s := 6731244) (p := 39) (r := 2) (by decide) h61 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h63 := split_prime (n := 3536379) (s := 6731244) (p := 37) (r := 2) (by decide) h62 (fun _ => h58)
  have h64 := split_prime (n := 3536379) (s := 6731244) (p := 35) (r := 2) (by decide) h63 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h65 := split_prime (n := 3536379) (s := 6731244) (p := 33) (r := 2) (by decide) h64 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h66 := split_prime (n := 3536379) (s := 6731244) (p := 31) (r := 2) (by decide) h65 (fun _ => h57)
  have h67 := split_prime (n := 3536379) (s := 6731244) (p := 29) (r := 2) (by decide) h66 (fun _ => h54)
  have h68 := split_prime (n := 3536379) (s := 6731244) (p := 27) (r := 2) (by decide) h67 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h69 := split_prime (n := 3536379) (s := 6731244) (p := 25) (r := 2) (by decide) h68 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h70 := split_prime (n := 3536379) (s := 6731244) (p := 23) (r := 2) (by decide) h69 (fun _ => h51)
  have h71 := split_prime (n := 3536379) (s := 6731244) (p := 21) (r := 2) (by decide) h70 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h72 := split_jump (n := 3536379) (s := 6731244) (p := 13) (B := 19) (r := 2) (by decide) (by decide) h71
  have h73 := power 38900169 74604621 29 1 2 (by decide +kernel)
  have h74 := power 38900169 74604621 31 1 2 (by decide +kernel)
  have h75 := power 38900169 74604621 37 1 2 (by decide +kernel)
  have h76 := power 38900169 74604621 41 1 2 (by decide +kernel)
  have h77 := scan 38900169 74604621 43 3 (by decide +kernel)
  have h78 := split_prime (n := 38900169) (s := 74604621) (p := 41) (r := 2) (by decide) h77 (fun _ => h76)
  have h79 := split_prime (n := 38900169) (s := 74604621) (p := 39) (r := 2) (by decide) h78 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h80 := split_prime (n := 38900169) (s := 74604621) (p := 37) (r := 2) (by decide) h79 (fun _ => h75)
  have h81 := split_prime (n := 38900169) (s := 74604621) (p := 35) (r := 2) (by decide) h80 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h82 := split_prime (n := 38900169) (s := 74604621) (p := 33) (r := 2) (by decide) h81 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h83 := split_prime (n := 38900169) (s := 74604621) (p := 31) (r := 2) (by decide) h82 (fun _ => h74)
  have h84 := split_prime (n := 38900169) (s := 74604621) (p := 29) (r := 2) (by decide) h83 (fun _ => h73)
  have h85 := split_prime (n := 38900169) (s := 74604621) (p := 27) (r := 2) (by decide) h84 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h86 := split_prime (n := 38900169) (s := 74604621) (p := 25) (r := 2) (by decide) h85 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h87 := split_jump (n := 38900169) (s := 74604621) (p := 13) (B := 23) (r := 2) (by decide) (by decide) h86
  have h88 := power 427901859 821211768 29 1 2 (by decide +kernel)
  have h89 := power 427901859 821211768 31 1 2 (by decide +kernel)
  have h90 := power 427901859 821211768 37 1 2 (by decide +kernel)
  have h91 := power 427901859 821211768 41 1 2 (by decide +kernel)
  have h92 := scan 427901859 821211768 43 3 (by decide +kernel)
  have h93 := split_prime (n := 427901859) (s := 821211768) (p := 41) (r := 2) (by decide) h92 (fun _ => h91)
  have h94 := split_prime (n := 427901859) (s := 821211768) (p := 39) (r := 2) (by decide) h93 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h95 := split_prime (n := 427901859) (s := 821211768) (p := 37) (r := 2) (by decide) h94 (fun _ => h90)
  have h96 := split_prime (n := 427901859) (s := 821211768) (p := 35) (r := 2) (by decide) h95 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h97 := split_prime (n := 427901859) (s := 821211768) (p := 33) (r := 2) (by decide) h96 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h98 := split_prime (n := 427901859) (s := 821211768) (p := 31) (r := 2) (by decide) h97 (fun _ => h89)
  have h99 := split_prime (n := 427901859) (s := 821211768) (p := 29) (r := 2) (by decide) h98 (fun _ => h88)
  have h100 := split_prime (n := 427901859) (s := 821211768) (p := 27) (r := 2) (by decide) h99 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h101 := split_prime (n := 427901859) (s := 821211768) (p := 25) (r := 2) (by decide) h100 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h102 := split_jump (n := 427901859) (s := 821211768) (p := 13) (B := 23) (r := 2) (by decide) (by decide) h101
  have h103 := power 4706920449 9033890385 29 1 2 (by decide +kernel)
  have h104 := power 4706920449 9033890385 31 1 2 (by decide +kernel)
  have h105 := scan 4706920449 9033890385 33 3 (by decide +kernel)
  have h106 := split_prime (n := 4706920449) (s := 9033890385) (p := 31) (r := 2) (by decide) h105 (fun _ => h104)
  have h107 := split_prime (n := 4706920449) (s := 9033890385) (p := 29) (r := 2) (by decide) h106 (fun _ => h103)
  have h108 := split_prime (n := 4706920449) (s := 9033890385) (p := 27) (r := 2) (by decide) h107 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h109 := split_prime (n := 4706920449) (s := 9033890385) (p := 25) (r := 2) (by decide) h108 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h110 := split_jump (n := 4706920449) (s := 9033890385) (p := 13) (B := 23) (r := 2) (by decide) (by decide) h109
  have h111 := power 321489 560937 11 5 3 (by decide +kernel)
  have h112 := split_power (n := 321489) (s := 560937) (p := 11) (e := 4) (r := 3) h110 h111
  have h113 := split_power (n := 321489) (s := 560937) (p := 11) (e := 3) (r := 3) h102 h112
  have h114 := split_power (n := 321489) (s := 560937) (p := 11) (e := 2) (r := 3) h87 h113
  have h115 := split_power (n := 321489) (s := 560937) (p := 11) (e := 1) (r := 3) h72 h114
  have h116 := power 321489 560937 13 1 3 (by decide +kernel)
  have h117 := scan 5465313 10096866 19 3 (by decide +kernel)
  have h118 := power 92910321 172207659 19 1 2 (by decide +kernel)
  have h119 := scan 92910321 172207659 21 3 (by decide +kernel)
  have h120 := split_prime (n := 92910321) (s := 172207659) (p := 19) (r := 2) (by decide) h119 (fun _ => h118)
  have h121 := power 321489 560937 17 3 3 (by decide +kernel)
  have h122 := split_power (n := 321489) (s := 560937) (p := 17) (e := 2) (r := 3) h120 h121
  have h123 := split_power (n := 321489) (s := 560937) (p := 17) (e := 1) (r := 3) h117 h122
  have h124 := scan 321489 560937 19 4 (by decide +kernel)
  have h125 := split_prime (n := 321489) (s := 560937) (p := 17) (r := 3) (by decide) h124 (fun _ => h123)
  have h126 := split_prime (n := 321489) (s := 560937) (p := 15) (r := 3) (by decide) h125 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h127 := split_prime (n := 321489) (s := 560937) (p := 13) (r := 3) (by decide) h126 (fun _ => h116)
  have h128 := split_prime (n := 321489) (s := 560937) (p := 11) (r := 3) (by decide) h127 (fun _ => h115)
  have h129 := split_prime (n := 321489) (s := 560937) (p := 9) (r := 3) (by decide) h128 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h130 := power 569357019 1133683200 227 1 1 (by decide +kernel)
  have h131 := power 569357019 1133683200 229 1 1 (by decide +kernel)
  have h132 := power 569357019 1133683200 233 1 1 (by decide +kernel)
  have h133 := power 569357019 1133683200 239 1 1 (by decide +kernel)
  have h134 := power 569357019 1133683200 241 1 1 (by decide +kernel)
  have h135 := power 569357019 1133683200 251 1 1 (by decide +kernel)
  have h136 := power 569357019 1133683200 257 1 1 (by decide +kernel)
  have h137 := power 569357019 1133683200 263 1 1 (by decide +kernel)
  have h138 := power 569357019 1133683200 269 1 1 (by decide +kernel)
  have h139 := power 569357019 1133683200 271 1 1 (by decide +kernel)
  have h140 := power 569357019 1133683200 277 1 1 (by decide +kernel)
  have h141 := power 569357019 1133683200 281 1 1 (by decide +kernel)
  have h142 := power 569357019 1133683200 283 1 1 (by decide +kernel)
  have h143 := power 569357019 1133683200 293 1 1 (by decide +kernel)
  have h144 := power 569357019 1133683200 307 1 1 (by decide +kernel)
  have h145 := power 569357019 1133683200 311 1 1 (by decide +kernel)
  have h146 := power 569357019 1133683200 313 1 1 (by decide +kernel)
  have h147 := power 569357019 1133683200 317 1 1 (by decide +kernel)
  have h148 := power 569357019 1133683200 331 1 1 (by decide +kernel)
  have h149 := power 569357019 1133683200 337 1 1 (by decide +kernel)
  have h150 := power 569357019 1133683200 347 1 1 (by decide +kernel)
  have h151 := power 569357019 1133683200 349 1 1 (by decide +kernel)
  have h152 := power 569357019 1133683200 353 1 1 (by decide +kernel)
  have h153 := power 569357019 1133683200 359 1 1 (by decide +kernel)
  have h154 := power 569357019 1133683200 367 1 1 (by decide +kernel)
  have h155 := power 569357019 1133683200 373 1 1 (by decide +kernel)
  have h156 := power 569357019 1133683200 379 1 1 (by decide +kernel)
  have h157 := power 569357019 1133683200 383 1 1 (by decide +kernel)
  have h158 := power 569357019 1133683200 389 1 1 (by decide +kernel)
  have h159 := power 569357019 1133683200 397 1 1 (by decide +kernel)
  have h160 := power 569357019 1133683200 401 1 1 (by decide +kernel)
  have h161 := power 569357019 1133683200 409 1 1 (by decide +kernel)
  have h162 := scan 569357019 1133683200 411 2 (by decide +kernel)
  have h163 := split_prime (n := 569357019) (s := 1133683200) (p := 409) (r := 1) (by decide) h162 (fun _ => h161)
  have h164 := split_prime (n := 569357019) (s := 1133683200) (p := 407) (r := 1) (by decide) h163 (fun hp => False.elim ((by decide : ¬ Nat.Prime 407) hp))
  have h165 := split_prime (n := 569357019) (s := 1133683200) (p := 405) (r := 1) (by decide) h164 (fun hp => False.elim ((by decide : ¬ Nat.Prime 405) hp))
  have h166 := split_prime (n := 569357019) (s := 1133683200) (p := 403) (r := 1) (by decide) h165 (fun hp => False.elim ((by decide : ¬ Nat.Prime 403) hp))
  have h167 := split_prime (n := 569357019) (s := 1133683200) (p := 401) (r := 1) (by decide) h166 (fun _ => h160)
  have h168 := split_prime (n := 569357019) (s := 1133683200) (p := 399) (r := 1) (by decide) h167 (fun hp => False.elim ((by decide : ¬ Nat.Prime 399) hp))
  have h169 := split_prime (n := 569357019) (s := 1133683200) (p := 397) (r := 1) (by decide) h168 (fun _ => h159)
  have h170 := split_prime (n := 569357019) (s := 1133683200) (p := 395) (r := 1) (by decide) h169 (fun hp => False.elim ((by decide : ¬ Nat.Prime 395) hp))
  have h171 := split_prime (n := 569357019) (s := 1133683200) (p := 393) (r := 1) (by decide) h170 (fun hp => False.elim ((by decide : ¬ Nat.Prime 393) hp))
  have h172 := split_prime (n := 569357019) (s := 1133683200) (p := 391) (r := 1) (by decide) h171 (fun hp => False.elim ((by decide : ¬ Nat.Prime 391) hp))
  have h173 := split_prime (n := 569357019) (s := 1133683200) (p := 389) (r := 1) (by decide) h172 (fun _ => h158)
  have h174 := split_prime (n := 569357019) (s := 1133683200) (p := 387) (r := 1) (by decide) h173 (fun hp => False.elim ((by decide : ¬ Nat.Prime 387) hp))
  have h175 := split_prime (n := 569357019) (s := 1133683200) (p := 385) (r := 1) (by decide) h174 (fun hp => False.elim ((by decide : ¬ Nat.Prime 385) hp))
  have h176 := split_prime (n := 569357019) (s := 1133683200) (p := 383) (r := 1) (by decide) h175 (fun _ => h157)
  have h177 := split_prime (n := 569357019) (s := 1133683200) (p := 381) (r := 1) (by decide) h176 (fun hp => False.elim ((by decide : ¬ Nat.Prime 381) hp))
  have h178 := split_prime (n := 569357019) (s := 1133683200) (p := 379) (r := 1) (by decide) h177 (fun _ => h156)
  have h179 := split_prime (n := 569357019) (s := 1133683200) (p := 377) (r := 1) (by decide) h178 (fun hp => False.elim ((by decide : ¬ Nat.Prime 377) hp))
  have h180 := split_prime (n := 569357019) (s := 1133683200) (p := 375) (r := 1) (by decide) h179 (fun hp => False.elim ((by decide : ¬ Nat.Prime 375) hp))
  have h181 := split_prime (n := 569357019) (s := 1133683200) (p := 373) (r := 1) (by decide) h180 (fun _ => h155)
  have h182 := split_prime (n := 569357019) (s := 1133683200) (p := 371) (r := 1) (by decide) h181 (fun hp => False.elim ((by decide : ¬ Nat.Prime 371) hp))
  have h183 := split_prime (n := 569357019) (s := 1133683200) (p := 369) (r := 1) (by decide) h182 (fun hp => False.elim ((by decide : ¬ Nat.Prime 369) hp))
  have h184 := split_prime (n := 569357019) (s := 1133683200) (p := 367) (r := 1) (by decide) h183 (fun _ => h154)
  have h185 := split_prime (n := 569357019) (s := 1133683200) (p := 365) (r := 1) (by decide) h184 (fun hp => False.elim ((by decide : ¬ Nat.Prime 365) hp))
  have h186 := split_prime (n := 569357019) (s := 1133683200) (p := 363) (r := 1) (by decide) h185 (fun hp => False.elim ((by decide : ¬ Nat.Prime 363) hp))
  have h187 := split_prime (n := 569357019) (s := 1133683200) (p := 361) (r := 1) (by decide) h186 (fun hp => False.elim ((by decide : ¬ Nat.Prime 361) hp))
  have h188 := split_prime (n := 569357019) (s := 1133683200) (p := 359) (r := 1) (by decide) h187 (fun _ => h153)
  have h189 := split_prime (n := 569357019) (s := 1133683200) (p := 357) (r := 1) (by decide) h188 (fun hp => False.elim ((by decide : ¬ Nat.Prime 357) hp))
  have h190 := split_prime (n := 569357019) (s := 1133683200) (p := 355) (r := 1) (by decide) h189 (fun hp => False.elim ((by decide : ¬ Nat.Prime 355) hp))
  have h191 := split_prime (n := 569357019) (s := 1133683200) (p := 353) (r := 1) (by decide) h190 (fun _ => h152)
  have h192 := split_prime (n := 569357019) (s := 1133683200) (p := 351) (r := 1) (by decide) h191 (fun hp => False.elim ((by decide : ¬ Nat.Prime 351) hp))
  have h193 := split_prime (n := 569357019) (s := 1133683200) (p := 349) (r := 1) (by decide) h192 (fun _ => h151)
  have h194 := split_prime (n := 569357019) (s := 1133683200) (p := 347) (r := 1) (by decide) h193 (fun _ => h150)
  have h195 := split_prime (n := 569357019) (s := 1133683200) (p := 345) (r := 1) (by decide) h194 (fun hp => False.elim ((by decide : ¬ Nat.Prime 345) hp))
  have h196 := split_prime (n := 569357019) (s := 1133683200) (p := 343) (r := 1) (by decide) h195 (fun hp => False.elim ((by decide : ¬ Nat.Prime 343) hp))
  have h197 := split_prime (n := 569357019) (s := 1133683200) (p := 341) (r := 1) (by decide) h196 (fun hp => False.elim ((by decide : ¬ Nat.Prime 341) hp))
  have h198 := split_prime (n := 569357019) (s := 1133683200) (p := 339) (r := 1) (by decide) h197 (fun hp => False.elim ((by decide : ¬ Nat.Prime 339) hp))
  have h199 := split_prime (n := 569357019) (s := 1133683200) (p := 337) (r := 1) (by decide) h198 (fun _ => h149)
  have h200 := split_prime (n := 569357019) (s := 1133683200) (p := 335) (r := 1) (by decide) h199 (fun hp => False.elim ((by decide : ¬ Nat.Prime 335) hp))
  have h201 := split_prime (n := 569357019) (s := 1133683200) (p := 333) (r := 1) (by decide) h200 (fun hp => False.elim ((by decide : ¬ Nat.Prime 333) hp))
  have h202 := split_prime (n := 569357019) (s := 1133683200) (p := 331) (r := 1) (by decide) h201 (fun _ => h148)
  have h203 := split_prime (n := 569357019) (s := 1133683200) (p := 329) (r := 1) (by decide) h202 (fun hp => False.elim ((by decide : ¬ Nat.Prime 329) hp))
  have h204 := split_prime (n := 569357019) (s := 1133683200) (p := 327) (r := 1) (by decide) h203 (fun hp => False.elim ((by decide : ¬ Nat.Prime 327) hp))
  have h205 := split_prime (n := 569357019) (s := 1133683200) (p := 325) (r := 1) (by decide) h204 (fun hp => False.elim ((by decide : ¬ Nat.Prime 325) hp))
  have h206 := split_prime (n := 569357019) (s := 1133683200) (p := 323) (r := 1) (by decide) h205 (fun hp => False.elim ((by decide : ¬ Nat.Prime 323) hp))
  have h207 := split_prime (n := 569357019) (s := 1133683200) (p := 321) (r := 1) (by decide) h206 (fun hp => False.elim ((by decide : ¬ Nat.Prime 321) hp))
  have h208 := split_prime (n := 569357019) (s := 1133683200) (p := 319) (r := 1) (by decide) h207 (fun hp => False.elim ((by decide : ¬ Nat.Prime 319) hp))
  have h209 := split_prime (n := 569357019) (s := 1133683200) (p := 317) (r := 1) (by decide) h208 (fun _ => h147)
  have h210 := split_prime (n := 569357019) (s := 1133683200) (p := 315) (r := 1) (by decide) h209 (fun hp => False.elim ((by decide : ¬ Nat.Prime 315) hp))
  have h211 := split_prime (n := 569357019) (s := 1133683200) (p := 313) (r := 1) (by decide) h210 (fun _ => h146)
  have h212 := split_prime (n := 569357019) (s := 1133683200) (p := 311) (r := 1) (by decide) h211 (fun _ => h145)
  have h213 := split_prime (n := 569357019) (s := 1133683200) (p := 309) (r := 1) (by decide) h212 (fun hp => False.elim ((by decide : ¬ Nat.Prime 309) hp))
  have h214 := split_prime (n := 569357019) (s := 1133683200) (p := 307) (r := 1) (by decide) h213 (fun _ => h144)
  have h215 := split_prime (n := 569357019) (s := 1133683200) (p := 305) (r := 1) (by decide) h214 (fun hp => False.elim ((by decide : ¬ Nat.Prime 305) hp))
  have h216 := split_prime (n := 569357019) (s := 1133683200) (p := 303) (r := 1) (by decide) h215 (fun hp => False.elim ((by decide : ¬ Nat.Prime 303) hp))
  have h217 := split_prime (n := 569357019) (s := 1133683200) (p := 301) (r := 1) (by decide) h216 (fun hp => False.elim ((by decide : ¬ Nat.Prime 301) hp))
  have h218 := split_prime (n := 569357019) (s := 1133683200) (p := 299) (r := 1) (by decide) h217 (fun hp => False.elim ((by decide : ¬ Nat.Prime 299) hp))
  have h219 := split_prime (n := 569357019) (s := 1133683200) (p := 297) (r := 1) (by decide) h218 (fun hp => False.elim ((by decide : ¬ Nat.Prime 297) hp))
  have h220 := split_prime (n := 569357019) (s := 1133683200) (p := 295) (r := 1) (by decide) h219 (fun hp => False.elim ((by decide : ¬ Nat.Prime 295) hp))
  have h221 := split_prime (n := 569357019) (s := 1133683200) (p := 293) (r := 1) (by decide) h220 (fun _ => h143)
  have h222 := split_prime (n := 569357019) (s := 1133683200) (p := 291) (r := 1) (by decide) h221 (fun hp => False.elim ((by decide : ¬ Nat.Prime 291) hp))
  have h223 := split_prime (n := 569357019) (s := 1133683200) (p := 289) (r := 1) (by decide) h222 (fun hp => False.elim ((by decide : ¬ Nat.Prime 289) hp))
  have h224 := split_prime (n := 569357019) (s := 1133683200) (p := 287) (r := 1) (by decide) h223 (fun hp => False.elim ((by decide : ¬ Nat.Prime 287) hp))
  have h225 := split_prime (n := 569357019) (s := 1133683200) (p := 285) (r := 1) (by decide) h224 (fun hp => False.elim ((by decide : ¬ Nat.Prime 285) hp))
  have h226 := split_prime (n := 569357019) (s := 1133683200) (p := 283) (r := 1) (by decide) h225 (fun _ => h142)
  have h227 := split_prime (n := 569357019) (s := 1133683200) (p := 281) (r := 1) (by decide) h226 (fun _ => h141)
  have h228 := split_prime (n := 569357019) (s := 1133683200) (p := 279) (r := 1) (by decide) h227 (fun hp => False.elim ((by decide : ¬ Nat.Prime 279) hp))
  have h229 := split_prime (n := 569357019) (s := 1133683200) (p := 277) (r := 1) (by decide) h228 (fun _ => h140)
  have h230 := split_prime (n := 569357019) (s := 1133683200) (p := 275) (r := 1) (by decide) h229 (fun hp => False.elim ((by decide : ¬ Nat.Prime 275) hp))
  have h231 := split_prime (n := 569357019) (s := 1133683200) (p := 273) (r := 1) (by decide) h230 (fun hp => False.elim ((by decide : ¬ Nat.Prime 273) hp))
  have h232 := split_prime (n := 569357019) (s := 1133683200) (p := 271) (r := 1) (by decide) h231 (fun _ => h139)
  have h233 := split_prime (n := 569357019) (s := 1133683200) (p := 269) (r := 1) (by decide) h232 (fun _ => h138)
  have h234 := split_prime (n := 569357019) (s := 1133683200) (p := 267) (r := 1) (by decide) h233 (fun hp => False.elim ((by decide : ¬ Nat.Prime 267) hp))
  have h235 := split_prime (n := 569357019) (s := 1133683200) (p := 265) (r := 1) (by decide) h234 (fun hp => False.elim ((by decide : ¬ Nat.Prime 265) hp))
  have h236 := split_prime (n := 569357019) (s := 1133683200) (p := 263) (r := 1) (by decide) h235 (fun _ => h137)
  have h237 := split_prime (n := 569357019) (s := 1133683200) (p := 261) (r := 1) (by decide) h236 (fun hp => False.elim ((by decide : ¬ Nat.Prime 261) hp))
  have h238 := split_prime (n := 569357019) (s := 1133683200) (p := 259) (r := 1) (by decide) h237 (fun hp => False.elim ((by decide : ¬ Nat.Prime 259) hp))
  have h239 := split_prime (n := 569357019) (s := 1133683200) (p := 257) (r := 1) (by decide) h238 (fun _ => h136)
  have h240 := split_prime (n := 569357019) (s := 1133683200) (p := 255) (r := 1) (by decide) h239 (fun hp => False.elim ((by decide : ¬ Nat.Prime 255) hp))
  have h241 := split_prime (n := 569357019) (s := 1133683200) (p := 253) (r := 1) (by decide) h240 (fun hp => False.elim ((by decide : ¬ Nat.Prime 253) hp))
  have h242 := split_prime (n := 569357019) (s := 1133683200) (p := 251) (r := 1) (by decide) h241 (fun _ => h135)
  have h243 := split_prime (n := 569357019) (s := 1133683200) (p := 249) (r := 1) (by decide) h242 (fun hp => False.elim ((by decide : ¬ Nat.Prime 249) hp))
  have h244 := split_prime (n := 569357019) (s := 1133683200) (p := 247) (r := 1) (by decide) h243 (fun hp => False.elim ((by decide : ¬ Nat.Prime 247) hp))
  have h245 := split_prime (n := 569357019) (s := 1133683200) (p := 245) (r := 1) (by decide) h244 (fun hp => False.elim ((by decide : ¬ Nat.Prime 245) hp))
  have h246 := split_prime (n := 569357019) (s := 1133683200) (p := 243) (r := 1) (by decide) h245 (fun hp => False.elim ((by decide : ¬ Nat.Prime 243) hp))
  have h247 := split_prime (n := 569357019) (s := 1133683200) (p := 241) (r := 1) (by decide) h246 (fun _ => h134)
  have h248 := split_prime (n := 569357019) (s := 1133683200) (p := 239) (r := 1) (by decide) h247 (fun _ => h133)
  have h249 := split_prime (n := 569357019) (s := 1133683200) (p := 237) (r := 1) (by decide) h248 (fun hp => False.elim ((by decide : ¬ Nat.Prime 237) hp))
  have h250 := split_prime (n := 569357019) (s := 1133683200) (p := 235) (r := 1) (by decide) h249 (fun hp => False.elim ((by decide : ¬ Nat.Prime 235) hp))
  have h251 := split_prime (n := 569357019) (s := 1133683200) (p := 233) (r := 1) (by decide) h250 (fun _ => h132)
  have h252 := split_prime (n := 569357019) (s := 1133683200) (p := 231) (r := 1) (by decide) h251 (fun hp => False.elim ((by decide : ¬ Nat.Prime 231) hp))
  have h253 := split_prime (n := 569357019) (s := 1133683200) (p := 229) (r := 1) (by decide) h252 (fun _ => h131)
  have h254 := split_prime (n := 569357019) (s := 1133683200) (p := 227) (r := 1) (by decide) h253 (fun _ => h130)
  have h255 := split_jump (n := 569357019) (s := 1133683200) (p := 25) (B := 225) (r := 1) (by decide) (by decide) h254
  have h256 := power 24754653 47236800 23 2 2 (by decide +kernel)
  have h257 := split_power (n := 24754653) (s := 47236800) (p := 23) (e := 1) (r := 2) h255 h256
  have h258 := scan 717884937 1417104000 31 2 (by decide +kernel)
  have h259 := power 24754653 47236800 29 2 2 (by decide +kernel)
  have h260 := split_power (n := 24754653) (s := 47236800) (p := 29) (e := 1) (r := 2) h258 h259
  have h261 := scan 767394243 1511577600 33 2 (by decide +kernel)
  have h262 := power 24754653 47236800 31 2 2 (by decide +kernel)
  have h263 := split_power (n := 24754653) (s := 47236800) (p := 31) (e := 1) (r := 2) h261 h262
  have h264 := power 24754653 47236800 37 1 2 (by decide +kernel)
  have h265 := power 24754653 47236800 41 1 2 (by decide +kernel)
  have h266 := power 24754653 47236800 43 1 2 (by decide +kernel)
  have h267 := scan 24754653 47236800 45 3 (by decide +kernel)
  have h268 := split_prime (n := 24754653) (s := 47236800) (p := 43) (r := 2) (by decide) h267 (fun _ => h266)
  have h269 := split_prime (n := 24754653) (s := 47236800) (p := 41) (r := 2) (by decide) h268 (fun _ => h265)
  have h270 := split_prime (n := 24754653) (s := 47236800) (p := 39) (r := 2) (by decide) h269 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h271 := split_prime (n := 24754653) (s := 47236800) (p := 37) (r := 2) (by decide) h270 (fun _ => h264)
  have h272 := split_prime (n := 24754653) (s := 47236800) (p := 35) (r := 2) (by decide) h271 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h273 := split_prime (n := 24754653) (s := 47236800) (p := 33) (r := 2) (by decide) h272 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h274 := split_prime (n := 24754653) (s := 47236800) (p := 31) (r := 2) (by decide) h273 (fun _ => h263)
  have h275 := split_prime (n := 24754653) (s := 47236800) (p := 29) (r := 2) (by decide) h274 (fun _ => h260)
  have h276 := split_prime (n := 24754653) (s := 47236800) (p := 27) (r := 2) (by decide) h275 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h277 := split_prime (n := 24754653) (s := 47236800) (p := 25) (r := 2) (by decide) h276 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h278 := split_prime (n := 24754653) (s := 47236800) (p := 23) (r := 2) (by decide) h277 (fun _ => h257)
  have h279 := split_prime (n := 24754653) (s := 47236800) (p := 21) (r := 2) (by decide) h278 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h280 := split_jump (n := 24754653) (s := 47236800) (p := 13) (B := 19) (r := 2) (by decide) (by decide) h279
  have h281 := power 272301183 523541200 29 1 2 (by decide +kernel)
  have h282 := power 272301183 523541200 31 1 2 (by decide +kernel)
  have h283 := power 272301183 523541200 37 1 2 (by decide +kernel)
  have h284 := power 272301183 523541200 41 1 2 (by decide +kernel)
  have h285 := power 272301183 523541200 43 1 2 (by decide +kernel)
  have h286 := power 272301183 523541200 47 1 2 (by decide +kernel)
  have h287 := scan 272301183 523541200 49 3 (by decide +kernel)
  have h288 := split_prime (n := 272301183) (s := 523541200) (p := 47) (r := 2) (by decide) h287 (fun _ => h286)
  have h289 := split_prime (n := 272301183) (s := 523541200) (p := 45) (r := 2) (by decide) h288 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h290 := split_prime (n := 272301183) (s := 523541200) (p := 43) (r := 2) (by decide) h289 (fun _ => h285)
  have h291 := split_prime (n := 272301183) (s := 523541200) (p := 41) (r := 2) (by decide) h290 (fun _ => h284)
  have h292 := split_prime (n := 272301183) (s := 523541200) (p := 39) (r := 2) (by decide) h291 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h293 := split_prime (n := 272301183) (s := 523541200) (p := 37) (r := 2) (by decide) h292 (fun _ => h283)
  have h294 := split_prime (n := 272301183) (s := 523541200) (p := 35) (r := 2) (by decide) h293 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h295 := split_prime (n := 272301183) (s := 523541200) (p := 33) (r := 2) (by decide) h294 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h296 := split_prime (n := 272301183) (s := 523541200) (p := 31) (r := 2) (by decide) h295 (fun _ => h282)
  have h297 := split_prime (n := 272301183) (s := 523541200) (p := 29) (r := 2) (by decide) h296 (fun _ => h281)
  have h298 := split_prime (n := 272301183) (s := 523541200) (p := 27) (r := 2) (by decide) h297 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h299 := split_prime (n := 272301183) (s := 523541200) (p := 25) (r := 2) (by decide) h298 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h300 := split_jump (n := 272301183) (s := 523541200) (p := 13) (B := 23) (r := 2) (by decide) (by decide) h299
  have h301 := power 2995313013 5762889600 29 1 2 (by decide +kernel)
  have h302 := power 2995313013 5762889600 31 1 2 (by decide +kernel)
  have h303 := power 2995313013 5762889600 37 1 2 (by decide +kernel)
  have h304 := scan 2995313013 5762889600 39 3 (by decide +kernel)
  have h305 := split_prime (n := 2995313013) (s := 5762889600) (p := 37) (r := 2) (by decide) h304 (fun _ => h303)
  have h306 := split_prime (n := 2995313013) (s := 5762889600) (p := 35) (r := 2) (by decide) h305 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h307 := split_prime (n := 2995313013) (s := 5762889600) (p := 33) (r := 2) (by decide) h306 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h308 := split_prime (n := 2995313013) (s := 5762889600) (p := 31) (r := 2) (by decide) h307 (fun _ => h302)
  have h309 := split_prime (n := 2995313013) (s := 5762889600) (p := 29) (r := 2) (by decide) h308 (fun _ => h301)
  have h310 := split_prime (n := 2995313013) (s := 5762889600) (p := 27) (r := 2) (by decide) h309 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h311 := split_jump (n := 2995313013) (s := 5762889600) (p := 13) (B := 25) (r := 2) (by decide) (by decide) h310
  have h312 := power 2250423 3936400 11 4 3 (by decide +kernel)
  have h313 := split_power (n := 2250423) (s := 3936400) (p := 11) (e := 3) (r := 3) h311 h312
  have h314 := split_power (n := 2250423) (s := 3936400) (p := 11) (e := 2) (r := 3) h300 h313
  have h315 := split_power (n := 2250423) (s := 3936400) (p := 11) (e := 1) (r := 3) h280 h314
  have h316 := power 29255499 55109600 17 1 2 (by decide +kernel)
  have h317 := power 29255499 55109600 19 1 2 (by decide +kernel)
  have h318 := scan 29255499 55109600 21 3 (by decide +kernel)
  have h319 := split_prime (n := 29255499) (s := 55109600) (p := 19) (r := 2) (by decide) h318 (fun _ => h317)
  have h320 := split_prime (n := 29255499) (s := 55109600) (p := 17) (r := 2) (by decide) h319 (fun _ => h316)
  have h321 := split_jump (n := 29255499) (s := 55109600) (p := 15) (B := 15) (r := 2) (by decide) (by decide) h320
  have h322 := scan 380321487 720361200 15 3 (by decide +kernel)
  have h323 := power 2250423 3936400 13 3 3 (by decide +kernel)
  have h324 := split_power (n := 2250423) (s := 3936400) (p := 13) (e := 2) (r := 3) h322 h323
  have h325 := split_power (n := 2250423) (s := 3936400) (p := 13) (e := 1) (r := 3) h321 h324
  have h326 := power 38257191 70855200 19 1 2 (by decide +kernel)
  have h327 := scan 38257191 70855200 21 3 (by decide +kernel)
  have h328 := split_prime (n := 38257191) (s := 70855200) (p := 19) (r := 2) (by decide) h327 (fun _ => h326)
  have h329 := power 650372247 1208474800 19 1 2 (by decide +kernel)
  have h330 := scan 650372247 1208474800 21 3 (by decide +kernel)
  have h331 := split_prime (n := 650372247) (s := 1208474800) (p := 19) (r := 2) (by decide) h330 (fun _ => h329)
  have h332 := power 2250423 3936400 17 3 3 (by decide +kernel)
  have h333 := split_power (n := 2250423) (s := 3936400) (p := 17) (e := 2) (r := 3) h331 h332
  have h334 := split_power (n := 2250423) (s := 3936400) (p := 17) (e := 1) (r := 3) h328 h333
  have h335 := scan 42758037 78728000 21 3 (by decide +kernel)
  have h336 := scan 812402703 1499768400 21 3 (by decide +kernel)
  have h337 := power 2250423 3936400 19 3 3 (by decide +kernel)
  have h338 := split_power (n := 2250423) (s := 3936400) (p := 19) (e := 2) (r := 3) h336 h337
  have h339 := split_power (n := 2250423) (s := 3936400) (p := 19) (e := 1) (r := 3) h335 h338
  have h340 := scan 2250423 3936400 21 4 (by decide +kernel)
  have h341 := split_prime (n := 2250423) (s := 3936400) (p := 19) (r := 3) (by decide) h340 (fun _ => h339)
  have h342 := split_prime (n := 2250423) (s := 3936400) (p := 17) (r := 3) (by decide) h341 (fun _ => h334)
  have h343 := split_prime (n := 2250423) (s := 3936400) (p := 15) (r := 3) (by decide) h342 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h344 := split_prime (n := 2250423) (s := 3936400) (p := 13) (r := 3) (by decide) h343 (fun _ => h325)
  have h345 := split_prime (n := 2250423) (s := 3936400) (p := 11) (r := 3) (by decide) h344 (fun _ => h315)
  have h346 := split_prime (n := 2250423) (s := 3936400) (p := 9) (r := 3) (by decide) h345 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h347 := power 3985499133 7938616608 251 1 1 (by decide +kernel)
  have h348 := power 3985499133 7938616608 257 1 1 (by decide +kernel)
  have h349 := power 3985499133 7938616608 263 1 1 (by decide +kernel)
  have h350 := power 3985499133 7938616608 269 1 1 (by decide +kernel)
  have h351 := power 3985499133 7938616608 271 1 1 (by decide +kernel)
  have h352 := power 3985499133 7938616608 277 1 1 (by decide +kernel)
  have h353 := power 3985499133 7938616608 281 1 1 (by decide +kernel)
  have h354 := power 3985499133 7938616608 283 1 1 (by decide +kernel)
  have h355 := power 3985499133 7938616608 293 1 1 (by decide +kernel)
  have h356 := power 3985499133 7938616608 307 1 1 (by decide +kernel)
  have h357 := power 3985499133 7938616608 311 1 1 (by decide +kernel)
  have h358 := power 3985499133 7938616608 313 1 1 (by decide +kernel)
  have h359 := power 3985499133 7938616608 317 1 1 (by decide +kernel)
  have h360 := power 3985499133 7938616608 331 1 1 (by decide +kernel)
  have h361 := power 3985499133 7938616608 337 1 1 (by decide +kernel)
  have h362 := power 3985499133 7938616608 347 1 1 (by decide +kernel)
  have h363 := power 3985499133 7938616608 349 1 1 (by decide +kernel)
  have h364 := power 3985499133 7938616608 353 1 1 (by decide +kernel)
  have h365 := power 3985499133 7938616608 359 1 1 (by decide +kernel)
  have h366 := scan 3985499133 7938616608 361 2 (by decide +kernel)
  have h367 := split_prime (n := 3985499133) (s := 7938616608) (p := 359) (r := 1) (by decide) h366 (fun _ => h365)
  have h368 := split_prime (n := 3985499133) (s := 7938616608) (p := 357) (r := 1) (by decide) h367 (fun hp => False.elim ((by decide : ¬ Nat.Prime 357) hp))
  have h369 := split_prime (n := 3985499133) (s := 7938616608) (p := 355) (r := 1) (by decide) h368 (fun hp => False.elim ((by decide : ¬ Nat.Prime 355) hp))
  have h370 := split_prime (n := 3985499133) (s := 7938616608) (p := 353) (r := 1) (by decide) h369 (fun _ => h364)
  have h371 := split_prime (n := 3985499133) (s := 7938616608) (p := 351) (r := 1) (by decide) h370 (fun hp => False.elim ((by decide : ¬ Nat.Prime 351) hp))
  have h372 := split_prime (n := 3985499133) (s := 7938616608) (p := 349) (r := 1) (by decide) h371 (fun _ => h363)
  have h373 := split_prime (n := 3985499133) (s := 7938616608) (p := 347) (r := 1) (by decide) h372 (fun _ => h362)
  have h374 := split_prime (n := 3985499133) (s := 7938616608) (p := 345) (r := 1) (by decide) h373 (fun hp => False.elim ((by decide : ¬ Nat.Prime 345) hp))
  have h375 := split_prime (n := 3985499133) (s := 7938616608) (p := 343) (r := 1) (by decide) h374 (fun hp => False.elim ((by decide : ¬ Nat.Prime 343) hp))
  have h376 := split_prime (n := 3985499133) (s := 7938616608) (p := 341) (r := 1) (by decide) h375 (fun hp => False.elim ((by decide : ¬ Nat.Prime 341) hp))
  have h377 := split_prime (n := 3985499133) (s := 7938616608) (p := 339) (r := 1) (by decide) h376 (fun hp => False.elim ((by decide : ¬ Nat.Prime 339) hp))
  have h378 := split_prime (n := 3985499133) (s := 7938616608) (p := 337) (r := 1) (by decide) h377 (fun _ => h361)
  have h379 := split_prime (n := 3985499133) (s := 7938616608) (p := 335) (r := 1) (by decide) h378 (fun hp => False.elim ((by decide : ¬ Nat.Prime 335) hp))
  have h380 := split_prime (n := 3985499133) (s := 7938616608) (p := 333) (r := 1) (by decide) h379 (fun hp => False.elim ((by decide : ¬ Nat.Prime 333) hp))
  have h381 := split_prime (n := 3985499133) (s := 7938616608) (p := 331) (r := 1) (by decide) h380 (fun _ => h360)
  have h382 := split_prime (n := 3985499133) (s := 7938616608) (p := 329) (r := 1) (by decide) h381 (fun hp => False.elim ((by decide : ¬ Nat.Prime 329) hp))
  have h383 := split_prime (n := 3985499133) (s := 7938616608) (p := 327) (r := 1) (by decide) h382 (fun hp => False.elim ((by decide : ¬ Nat.Prime 327) hp))
  have h384 := split_prime (n := 3985499133) (s := 7938616608) (p := 325) (r := 1) (by decide) h383 (fun hp => False.elim ((by decide : ¬ Nat.Prime 325) hp))
  have h385 := split_prime (n := 3985499133) (s := 7938616608) (p := 323) (r := 1) (by decide) h384 (fun hp => False.elim ((by decide : ¬ Nat.Prime 323) hp))
  have h386 := split_prime (n := 3985499133) (s := 7938616608) (p := 321) (r := 1) (by decide) h385 (fun hp => False.elim ((by decide : ¬ Nat.Prime 321) hp))
  have h387 := split_prime (n := 3985499133) (s := 7938616608) (p := 319) (r := 1) (by decide) h386 (fun hp => False.elim ((by decide : ¬ Nat.Prime 319) hp))
  have h388 := split_prime (n := 3985499133) (s := 7938616608) (p := 317) (r := 1) (by decide) h387 (fun _ => h359)
  have h389 := split_prime (n := 3985499133) (s := 7938616608) (p := 315) (r := 1) (by decide) h388 (fun hp => False.elim ((by decide : ¬ Nat.Prime 315) hp))
  have h390 := split_prime (n := 3985499133) (s := 7938616608) (p := 313) (r := 1) (by decide) h389 (fun _ => h358)
  have h391 := split_prime (n := 3985499133) (s := 7938616608) (p := 311) (r := 1) (by decide) h390 (fun _ => h357)
  have h392 := split_prime (n := 3985499133) (s := 7938616608) (p := 309) (r := 1) (by decide) h391 (fun hp => False.elim ((by decide : ¬ Nat.Prime 309) hp))
  have h393 := split_prime (n := 3985499133) (s := 7938616608) (p := 307) (r := 1) (by decide) h392 (fun _ => h356)
  have h394 := split_prime (n := 3985499133) (s := 7938616608) (p := 305) (r := 1) (by decide) h393 (fun hp => False.elim ((by decide : ¬ Nat.Prime 305) hp))
  have h395 := split_prime (n := 3985499133) (s := 7938616608) (p := 303) (r := 1) (by decide) h394 (fun hp => False.elim ((by decide : ¬ Nat.Prime 303) hp))
  have h396 := split_prime (n := 3985499133) (s := 7938616608) (p := 301) (r := 1) (by decide) h395 (fun hp => False.elim ((by decide : ¬ Nat.Prime 301) hp))
  have h397 := split_prime (n := 3985499133) (s := 7938616608) (p := 299) (r := 1) (by decide) h396 (fun hp => False.elim ((by decide : ¬ Nat.Prime 299) hp))
  have h398 := split_prime (n := 3985499133) (s := 7938616608) (p := 297) (r := 1) (by decide) h397 (fun hp => False.elim ((by decide : ¬ Nat.Prime 297) hp))
  have h399 := split_prime (n := 3985499133) (s := 7938616608) (p := 295) (r := 1) (by decide) h398 (fun hp => False.elim ((by decide : ¬ Nat.Prime 295) hp))
  have h400 := split_prime (n := 3985499133) (s := 7938616608) (p := 293) (r := 1) (by decide) h399 (fun _ => h355)
  have h401 := split_prime (n := 3985499133) (s := 7938616608) (p := 291) (r := 1) (by decide) h400 (fun hp => False.elim ((by decide : ¬ Nat.Prime 291) hp))
  have h402 := split_prime (n := 3985499133) (s := 7938616608) (p := 289) (r := 1) (by decide) h401 (fun hp => False.elim ((by decide : ¬ Nat.Prime 289) hp))
  have h403 := split_prime (n := 3985499133) (s := 7938616608) (p := 287) (r := 1) (by decide) h402 (fun hp => False.elim ((by decide : ¬ Nat.Prime 287) hp))
  have h404 := split_prime (n := 3985499133) (s := 7938616608) (p := 285) (r := 1) (by decide) h403 (fun hp => False.elim ((by decide : ¬ Nat.Prime 285) hp))
  have h405 := split_prime (n := 3985499133) (s := 7938616608) (p := 283) (r := 1) (by decide) h404 (fun _ => h354)
  have h406 := split_prime (n := 3985499133) (s := 7938616608) (p := 281) (r := 1) (by decide) h405 (fun _ => h353)
  have h407 := split_prime (n := 3985499133) (s := 7938616608) (p := 279) (r := 1) (by decide) h406 (fun hp => False.elim ((by decide : ¬ Nat.Prime 279) hp))
  have h408 := split_prime (n := 3985499133) (s := 7938616608) (p := 277) (r := 1) (by decide) h407 (fun _ => h352)
  have h409 := split_prime (n := 3985499133) (s := 7938616608) (p := 275) (r := 1) (by decide) h408 (fun hp => False.elim ((by decide : ¬ Nat.Prime 275) hp))
  have h410 := split_prime (n := 3985499133) (s := 7938616608) (p := 273) (r := 1) (by decide) h409 (fun hp => False.elim ((by decide : ¬ Nat.Prime 273) hp))
  have h411 := split_prime (n := 3985499133) (s := 7938616608) (p := 271) (r := 1) (by decide) h410 (fun _ => h351)
  have h412 := split_prime (n := 3985499133) (s := 7938616608) (p := 269) (r := 1) (by decide) h411 (fun _ => h350)
  have h413 := split_prime (n := 3985499133) (s := 7938616608) (p := 267) (r := 1) (by decide) h412 (fun hp => False.elim ((by decide : ¬ Nat.Prime 267) hp))
  have h414 := split_prime (n := 3985499133) (s := 7938616608) (p := 265) (r := 1) (by decide) h413 (fun hp => False.elim ((by decide : ¬ Nat.Prime 265) hp))
  have h415 := split_prime (n := 3985499133) (s := 7938616608) (p := 263) (r := 1) (by decide) h414 (fun _ => h349)
  have h416 := split_prime (n := 3985499133) (s := 7938616608) (p := 261) (r := 1) (by decide) h415 (fun hp => False.elim ((by decide : ¬ Nat.Prime 261) hp))
  have h417 := split_prime (n := 3985499133) (s := 7938616608) (p := 259) (r := 1) (by decide) h416 (fun hp => False.elim ((by decide : ¬ Nat.Prime 259) hp))
  have h418 := split_prime (n := 3985499133) (s := 7938616608) (p := 257) (r := 1) (by decide) h417 (fun _ => h348)
  have h419 := split_prime (n := 3985499133) (s := 7938616608) (p := 255) (r := 1) (by decide) h418 (fun hp => False.elim ((by decide : ¬ Nat.Prime 255) hp))
  have h420 := split_prime (n := 3985499133) (s := 7938616608) (p := 253) (r := 1) (by decide) h419 (fun hp => False.elim ((by decide : ¬ Nat.Prime 253) hp))
  have h421 := split_prime (n := 3985499133) (s := 7938616608) (p := 251) (r := 1) (by decide) h420 (fun _ => h347)
  have h422 := split_prime (n := 3985499133) (s := 7938616608) (p := 249) (r := 1) (by decide) h421 (fun hp => False.elim ((by decide : ¬ Nat.Prime 249) hp))
  have h423 := split_prime (n := 3985499133) (s := 7938616608) (p := 247) (r := 1) (by decide) h422 (fun hp => False.elim ((by decide : ¬ Nat.Prime 247) hp))
  have h424 := split_jump (n := 3985499133) (s := 7938616608) (p := 25) (B := 245) (r := 1) (by decide) (by decide) h423
  have h425 := power 173282571 330775692 23 2 2 (by decide +kernel)
  have h426 := split_power (n := 173282571) (s := 330775692) (p := 23) (e := 1) (r := 2) h424 h425
  have h427 := power 173282571 330775692 29 1 2 (by decide +kernel)
  have h428 := power 173282571 330775692 31 1 2 (by decide +kernel)
  have h429 := power 173282571 330775692 37 1 2 (by decide +kernel)
  have h430 := power 173282571 330775692 41 1 2 (by decide +kernel)
  have h431 := scan 173282571 330775692 43 3 (by decide +kernel)
  have h432 := split_prime (n := 173282571) (s := 330775692) (p := 41) (r := 2) (by decide) h431 (fun _ => h430)
  have h433 := split_prime (n := 173282571) (s := 330775692) (p := 39) (r := 2) (by decide) h432 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h434 := split_prime (n := 173282571) (s := 330775692) (p := 37) (r := 2) (by decide) h433 (fun _ => h429)
  have h435 := split_prime (n := 173282571) (s := 330775692) (p := 35) (r := 2) (by decide) h434 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h436 := split_prime (n := 173282571) (s := 330775692) (p := 33) (r := 2) (by decide) h435 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h437 := split_prime (n := 173282571) (s := 330775692) (p := 31) (r := 2) (by decide) h436 (fun _ => h428)
  have h438 := split_prime (n := 173282571) (s := 330775692) (p := 29) (r := 2) (by decide) h437 (fun _ => h427)
  have h439 := split_prime (n := 173282571) (s := 330775692) (p := 27) (r := 2) (by decide) h438 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h440 := split_prime (n := 173282571) (s := 330775692) (p := 25) (r := 2) (by decide) h439 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h441 := split_prime (n := 173282571) (s := 330775692) (p := 23) (r := 2) (by decide) h440 (fun _ => h426)
  have h442 := split_prime (n := 173282571) (s := 330775692) (p := 21) (r := 2) (by decide) h441 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h443 := split_jump (n := 173282571) (s := 330775692) (p := 13) (B := 19) (r := 2) (by decide) (by decide) h442
  have h444 := power 1906108281 3666097253 29 1 2 (by decide +kernel)
  have h445 := power 1906108281 3666097253 31 1 2 (by decide +kernel)
  have h446 := scan 1906108281 3666097253 33 3 (by decide +kernel)
  have h447 := split_prime (n := 1906108281) (s := 3666097253) (p := 31) (r := 2) (by decide) h446 (fun _ => h445)
  have h448 := split_prime (n := 1906108281) (s := 3666097253) (p := 29) (r := 2) (by decide) h447 (fun _ => h444)
  have h449 := split_prime (n := 1906108281) (s := 3666097253) (p := 27) (r := 2) (by decide) h448 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h450 := split_jump (n := 1906108281) (s := 3666097253) (p := 13) (B := 25) (r := 2) (by decide) (by decide) h449
  have h451 := power 15752961 27564641 11 3 3 (by decide +kernel)
  have h452 := split_power (n := 15752961) (s := 27564641) (p := 11) (e := 2) (r := 3) h450 h451
  have h453 := split_power (n := 15752961) (s := 27564641) (p := 11) (e := 1) (r := 3) h443 h452
  have h454 := scan 204788493 385904974 15 3 (by decide +kernel)
  have h455 := power 15752961 27564641 13 2 3 (by decide +kernel)
  have h456 := split_power (n := 15752961) (s := 27564641) (p := 13) (e := 1) (r := 3) h454 h455
  have h457 := power 267800337 496163538 19 1 2 (by decide +kernel)
  have h458 := scan 267800337 496163538 21 3 (by decide +kernel)
  have h459 := split_prime (n := 267800337) (s := 496163538) (p := 19) (r := 2) (by decide) h458 (fun _ => h457)
  have h460 := scan 4552605729 8462344787 19 3 (by decide +kernel)
  have h461 := power 15752961 27564641 17 3 3 (by decide +kernel)
  have h462 := split_power (n := 15752961) (s := 27564641) (p := 17) (e := 2) (r := 3) h460 h461
  have h463 := split_power (n := 15752961) (s := 27564641) (p := 17) (e := 1) (r := 3) h459 h462
  have h464 := scan 299306259 551292820 21 3 (by decide +kernel)
  have h465 := power 15752961 27564641 19 2 3 (by decide +kernel)
  have h466 := split_power (n := 15752961) (s := 27564641) (p := 19) (e := 1) (r := 3) h464 h465
  have h467 := scan 15752961 27564641 21 4 (by decide +kernel)
  have h468 := split_prime (n := 15752961) (s := 27564641) (p := 19) (r := 3) (by decide) h467 (fun _ => h466)
  have h469 := split_prime (n := 15752961) (s := 27564641) (p := 17) (r := 3) (by decide) h468 (fun _ => h463)
  have h470 := split_prime (n := 15752961) (s := 27564641) (p := 15) (r := 3) (by decide) h469 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h471 := split_prime (n := 15752961) (s := 27564641) (p := 13) (r := 3) (by decide) h470 (fun _ => h456)
  have h472 := split_prime (n := 15752961) (s := 27564641) (p := 11) (r := 3) (by decide) h471 (fun _ => h453)
  have h473 := split_prime (n := 15752961) (s := 27564641) (p := 9) (r := 3) (by decide) h472 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h474 := power 1212977997 2315547936 23 1 2 (by decide +kernel)
  have h475 := power 1212977997 2315547936 29 1 2 (by decide +kernel)
  have h476 := scan 1212977997 2315547936 31 3 (by decide +kernel)
  have h477 := split_prime (n := 1212977997) (s := 2315547936) (p := 29) (r := 2) (by decide) h476 (fun _ => h475)
  have h478 := split_prime (n := 1212977997) (s := 2315547936) (p := 27) (r := 2) (by decide) h477 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h479 := split_prime (n := 1212977997) (s := 2315547936) (p := 25) (r := 2) (by decide) h478 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h480 := split_prime (n := 1212977997) (s := 2315547936) (p := 23) (r := 2) (by decide) h479 (fun _ => h474)
  have h481 := split_prime (n := 1212977997) (s := 2315547936) (p := 21) (r := 2) (by decide) h480 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h482 := split_jump (n := 1212977997) (s := 2315547936) (p := 13) (B := 19) (r := 2) (by decide) (by decide) h481
  have h483 := power 110270727 192962328 11 2 3 (by decide +kernel)
  have h484 := split_power (n := 110270727) (s := 192962328) (p := 11) (e := 1) (r := 3) h482 h483
  have h485 := scan 110270727 192962328 13 4 (by decide +kernel)
  have h486 := split_prime (n := 110270727) (s := 192962328) (p := 11) (r := 3) (by decide) h485 (fun _ => h484)
  have h487 := split_prime (n := 110270727) (s := 192962328) (p := 9) (r := 3) (by decide) h486 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h488 := power 771895089 1350746137 11 1 3 (by decide +kernel)
  have h489 := power 771895089 1350746137 13 1 3 (by decide +kernel)
  have h490 := scan 771895089 1350746137 15 4 (by decide +kernel)
  have h491 := split_prime (n := 771895089) (s := 1350746137) (p := 13) (r := 3) (by decide) h490 (fun _ => h489)
  have h492 := split_prime (n := 771895089) (s := 1350746137) (p := 11) (r := 3) (by decide) h491 (fun _ => h488)
  have h493 := split_prime (n := 771895089) (s := 1350746137) (p := 9) (r := 3) (by decide) h492 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h494 := power 5403265623 9455232800 11 1 3 (by decide +kernel)
  have h495 := scan 5403265623 9455232800 13 4 (by decide +kernel)
  have h496 := split_prime (n := 5403265623) (s := 9455232800) (p := 11) (r := 3) (by decide) h495 (fun _ => h494)
  have h497 := split_prime (n := 5403265623) (s := 9455232800) (p := 9) (r := 3) (by decide) h496 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h498 := power 6561 9841 7 8 4 (by decide +kernel)
  have h499 := split_power (n := 6561) (s := 9841) (p := 7) (e := 7) (r := 4) h497 h498
  have h500 := split_power (n := 6561) (s := 9841) (p := 7) (e := 6) (r := 4) h493 h499
  have h501 := split_power (n := 6561) (s := 9841) (p := 7) (e := 5) (r := 4) h487 h500
  have h502 := split_power (n := 6561) (s := 9841) (p := 7) (e := 4) (r := 4) h473 h501
  have h503 := split_power (n := 6561) (s := 9841) (p := 7) (e := 3) (r := 4) h346 h502
  have h504 := split_power (n := 6561) (s := 9841) (p := 7) (e := 2) (r := 4) h129 h503
  exact h504

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd many count deficiency primeEq positive small
  apply noFiveTinyImpossible (allowed := fun n => n = 7) _ (by omega) noFive base prime coprime largest
    (by omega) odd many count deficiency primeEq bound positive small
  intro r _ _ hr
  have eq : r = 5 := by omega
  rw [value, eq]
  exact split_prime (n := 6561) (s := 9841) (p := 7) (r := 4) (by decide) withoutSeven
    (fun _ => split_power (n := 6561) (s := 9841) (p := 7) (e := 1) (r := 4)
      singleSeven multipleSevens)
