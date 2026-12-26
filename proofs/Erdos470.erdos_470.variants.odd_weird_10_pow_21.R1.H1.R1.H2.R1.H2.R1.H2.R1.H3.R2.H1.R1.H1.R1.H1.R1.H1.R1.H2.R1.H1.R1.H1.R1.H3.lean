import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-
The exponent of 3 is 8 and there are 8 distinct primes. Split the large
searches by the next prime or its exponent. Each remaining subtree is checked
by the kernel. Adapted Maurizio Parton’s search (with Codex, building on
the coordinate lemmas of #15985). The final prime occurs at least twice.
-/

namespace OddWeirdEightEightPrimeSearchCoordinates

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


end OddWeirdEightEightPrimeSearchCoordinates

namespace OddWeirdEightEightPrimeSearchCoordinates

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

end OddWeirdEightEightPrimeSearchCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdEightEightPrimeSearchCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdEightEightPrimeSearchCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdEightEightPrimeSearchCoordinates

namespace OddWeirdEightEightPrimeSearchCoordinates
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

end OddWeirdEightEightPrimeSearchCoordinates

namespace OddWeirdEightEightPrimeSearchCoordinates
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

end OddWeirdEightEightPrimeSearchCoordinates






namespace OddWeirdEightEightPrimeSearchTerminal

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

end OddWeirdEightEightPrimeSearchTerminal

namespace OddWeirdEightEightPrimeSearchArithmetic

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

end OddWeirdEightEightPrimeSearchArithmetic

namespace OddWeirdEightEightPrimeSearchFloors

open OddWeirdEightEightPrimeSearchCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdEightEightPrimeSearchArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdEightEightPrimeSearchArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdEightEightPrimeSearchFloors

namespace OddWeirdEightEightPrimeSearchFloors

open OddWeirdEightEightPrimeSearchCoordinates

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

end OddWeirdEightEightPrimeSearchFloors

namespace OddWeirdEightEightPrimeSearchFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdEightEightPrimeSearchArithmetic.primeTest p = true := by
  change (if OddWeirdEightEightPrimeSearchArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdEightEightPrimeSearchArithmetic.primeTest p = true
  by_cases test : OddWeirdEightEightPrimeSearchArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdEightEightPrimeSearchArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdEightEightPrimeSearchArithmetic.primeTest_true]
  · exact OddWeirdEightEightPrimeSearchArithmetic.primeTest_true p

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

end OddWeirdEightEightPrimeSearchFloors

namespace OddWeirdEightEightPrimeSearchArithmetic

open OddWeirdEightEightPrimeSearchCoordinates OddWeirdEightEightPrimeSearchFloors

private def Candidate (b s q e : ℕ) : Prop :=
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdEightEightPrimeSearchTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdEightEightPrimeSearchTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdEightEightPrimeSearchTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdEightEightPrimeSearchTerminal.powerSum q e := by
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
  let total := (s*divisorSum xs)*OddWeirdEightEightPrimeSearchTerminal.powerSum q e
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdEightEightPrimeSearchTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdEightEightPrimeSearchTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdEightEightPrimeSearchTerminal.checkTerminal_sound check current.1 current.2.1.le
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
  decide (147 ≤ n.gcd s) || OddWeirdEightEightPrimeSearchTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdEightEightPrimeSearchTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdEightEightPrimeSearchTerminal.lastPrime_eq current.1 current.2.1.le current.2.2.1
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

/- In the final two slots, q and t are lower bounds for the two remaining
primes. The second is repeated. One table lookup per bound suffices for
both size and abundancy, and nearly always the size bound forces exponent 1. -/
private def pairs (n s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, p =>
    let q := cachedAdvance p
    let t := cachedAdvance (q+1)
    decide (10^21 ≤ n*(q*t^2)) || decide (s*(q*t) ≤ 2*n*((q-1)*(t-1))) ||
      (decide (Odd q) && pairs n s fuel (q+2) &&
       (if 10^21 ≤ n*q^2*(q+2)^2 then terminal (n*q) (s*(1+q)) (q+2)
        else lastPowers n s q 44 1))

private theorem pairs_sound {n s p fuel : ℕ} (hp : 1 < p)
    (ok : pairs n s fuel p = true) : Search n s p 1 := by
  induction fuel generalizing p with
  | zero => simp [pairs] at ok
  | succ fuel ih =>
    simp only [pairs,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with (size | low) | step
    · apply close_size
      simpa only [minimum,cachedAdvance_eq] using size
    · apply close_low hp
      simpa only [numerator,denominator,Nat.mul_one,cachedAdvance_eq] using low
    · have hq : 0 < cachedAdvance p := by
        rw [cachedAdvance_eq]
        exact (Nat.zero_lt_of_lt hp).trans_le (advance_ge p 32)
      apply advance_search
      apply split_prime step.1.1 (ih (by omega) step.1.2)
      intro _
      have h := step.2
      split at h
      · rename_i bound
        apply split_power
        · simpa only [pow_one,powerSum,Nat.zero_add] using terminal_sound h
        · exact close_power_size hq (bound.trans (Nat.mul_le_mul_left _ (coarse_minimum _ 0)))
      · exact lastPowers_sound hq h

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
      else if r = 0 then decide (1 < p) && pairs n s 1500 p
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
          · rw [if_neg upper] at branch
            by_cases last : r = 0
            · subst r
              simp only [if_true,Bool.and_eq_true,decide_eq_true_eq] at branch
              exact pairs_sound branch.1 branch.2
            · simp only [if_neg last,Bool.and_eq_true,decide_eq_true_eq] at branch
              exact advance_search (split_prime branch.1.1 (ih branch.1.2) (fun _ => ih branch.2))

open OddWeirdEightEightPrimeSearchCoordinates OddWeirdEightEightPrimeSearchFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdEightEightPrimeSearchTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdEightEightPrimeSearchTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdEightEightPrimeSearchTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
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

end OddWeirdEightEightPrimeSearchArithmetic

open OddWeirdEightEightPrimeSearchArithmetic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem withoutSeven : (State.scan 6561 9841 9 6).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := power 938223 1653288 17 1 3 (by decide +kernel)
  have h2 := scan 938223 1653288 19 4 (by decide +kernel)
  have h3 := split_prime (n := 938223) (s := 1653288) (p := 17) (r := 3) (by decide) h2 (fun _ => h1)
  have h4 := split_prime (n := 938223) (s := 1653288) (p := 15) (r := 3) (by decide) h3 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h5 := power 72171 118092 13 2 4 (by decide +kernel)
  have h6 := split_power (n := 72171) (s := 118092) (p := 13) (e := 1) (r := 4) h4 h5
  have h7 := power 72171 118092 17 1 4 (by decide +kernel)
  have h8 := scan 72171 118092 19 5 (by decide +kernel)
  have h9 := split_prime (n := 72171) (s := 118092) (p := 17) (r := 4) (by decide) h8 (fun _ => h7)
  have h10 := split_prime (n := 72171) (s := 118092) (p := 15) (r := 4) (by decide) h9 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h11 := split_prime (n := 72171) (s := 118092) (p := 13) (r := 4) (by decide) h10 (fun _ => h6)
  have h12 := power 10320453 18323942 17 1 3 (by decide +kernel)
  have h13 := scan 10320453 18323942 19 4 (by decide +kernel)
  have h14 := split_prime (n := 10320453) (s := 18323942) (p := 17) (r := 3) (by decide) h13 (fun _ => h12)
  have h15 := split_prime (n := 10320453) (s := 18323942) (p := 15) (r := 3) (by decide) h14 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h16 := power 793881 1308853 13 2 4 (by decide +kernel)
  have h17 := split_power (n := 793881) (s := 1308853) (p := 13) (e := 1) (r := 4) h15 h16
  have h18 := scan 793881 1308853 15 5 (by decide +kernel)
  have h19 := split_prime (n := 793881) (s := 1308853) (p := 13) (r := 4) (by decide) h18 (fun _ => h17)
  have h20 := power 8732691 14407224 13 1 4 (by decide +kernel)
  have h21 := scan 8732691 14407224 15 5 (by decide +kernel)
  have h22 := split_prime (n := 8732691) (s := 14407224) (p := 13) (r := 4) (by decide) h21 (fun _ => h20)
  have h23 := power 6561 9841 11 4 5 (by decide +kernel)
  have h24 := split_power (n := 6561) (s := 9841) (p := 11) (e := 3) (r := 5) h22 h23
  have h25 := split_power (n := 6561) (s := 9841) (p := 11) (e := 2) (r := 5) h19 h24
  have h26 := split_power (n := 6561) (s := 9841) (p := 11) (e := 1) (r := 5) h11 h25
  have h27 := scan 6561 9841 13 6 (by decide +kernel)
  have h28 := split_prime (n := 6561) (s := 9841) (p := 11) (r := 5) (by decide) h27 (fun _ => h26)
  have h29 := split_prime (n := 6561) (s := 9841) (p := 9) (r := 5) (by decide) h28 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  exact h29

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem singleSeven : (State.scan 45927 78728 9 5).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := power 8588349 17005248 101 1 2 (by decide +kernel)
  have h2 := power 8588349 17005248 103 1 2 (by decide +kernel)
  have h3 := power 8588349 17005248 107 1 2 (by decide +kernel)
  have h4 := power 8588349 17005248 109 1 2 (by decide +kernel)
  have h5 := power 8588349 17005248 113 1 2 (by decide +kernel)
  have h6 := power 8588349 17005248 127 1 2 (by decide +kernel)
  have h7 := power 8588349 17005248 131 1 2 (by decide +kernel)
  have h8 := power 8588349 17005248 137 1 2 (by decide +kernel)
  have h9 := power 8588349 17005248 139 1 2 (by decide +kernel)
  have h10 := power 8588349 17005248 149 1 2 (by decide +kernel)
  have h11 := power 8588349 17005248 151 1 2 (by decide +kernel)
  have h12 := power 8588349 17005248 157 1 2 (by decide +kernel)
  have h13 := power 8588349 17005248 163 1 2 (by decide +kernel)
  have h14 := power 8588349 17005248 167 1 2 (by decide +kernel)
  have h15 := power 8588349 17005248 173 1 2 (by decide +kernel)
  have h16 := power 8588349 17005248 179 1 2 (by decide +kernel)
  have h17 := power 8588349 17005248 181 1 2 (by decide +kernel)
  have h18 := power 8588349 17005248 191 1 2 (by decide +kernel)
  have h19 := power 8588349 17005248 193 1 2 (by decide +kernel)
  have h20 := power 8588349 17005248 197 1 2 (by decide +kernel)
  have h21 := power 8588349 17005248 199 1 2 (by decide +kernel)
  have h22 := power 8588349 17005248 211 1 2 (by decide +kernel)
  have h23 := power 8588349 17005248 223 1 2 (by decide +kernel)
  have h24 := power 8588349 17005248 227 1 2 (by decide +kernel)
  have h25 := power 8588349 17005248 229 1 2 (by decide +kernel)
  have h26 := power 8588349 17005248 233 1 2 (by decide +kernel)
  have h27 := power 8588349 17005248 239 1 2 (by decide +kernel)
  have h28 := power 8588349 17005248 241 1 2 (by decide +kernel)
  have h29 := power 8588349 17005248 251 1 2 (by decide +kernel)
  have h30 := power 8588349 17005248 257 1 2 (by decide +kernel)
  have h31 := scan 8588349 17005248 259 3 (by decide +kernel)
  have h32 := split_prime (n := 8588349) (s := 17005248) (p := 257) (r := 2) (by decide) h31 (fun _ => h30)
  have h33 := split_prime (n := 8588349) (s := 17005248) (p := 255) (r := 2) (by decide) h32 (fun hp => False.elim ((by decide : ¬ Nat.Prime 255) hp))
  have h34 := split_prime (n := 8588349) (s := 17005248) (p := 253) (r := 2) (by decide) h33 (fun hp => False.elim ((by decide : ¬ Nat.Prime 253) hp))
  have h35 := split_prime (n := 8588349) (s := 17005248) (p := 251) (r := 2) (by decide) h34 (fun _ => h29)
  have h36 := split_prime (n := 8588349) (s := 17005248) (p := 249) (r := 2) (by decide) h35 (fun hp => False.elim ((by decide : ¬ Nat.Prime 249) hp))
  have h37 := split_prime (n := 8588349) (s := 17005248) (p := 247) (r := 2) (by decide) h36 (fun hp => False.elim ((by decide : ¬ Nat.Prime 247) hp))
  have h38 := split_prime (n := 8588349) (s := 17005248) (p := 245) (r := 2) (by decide) h37 (fun hp => False.elim ((by decide : ¬ Nat.Prime 245) hp))
  have h39 := split_prime (n := 8588349) (s := 17005248) (p := 243) (r := 2) (by decide) h38 (fun hp => False.elim ((by decide : ¬ Nat.Prime 243) hp))
  have h40 := split_prime (n := 8588349) (s := 17005248) (p := 241) (r := 2) (by decide) h39 (fun _ => h28)
  have h41 := split_prime (n := 8588349) (s := 17005248) (p := 239) (r := 2) (by decide) h40 (fun _ => h27)
  have h42 := split_prime (n := 8588349) (s := 17005248) (p := 237) (r := 2) (by decide) h41 (fun hp => False.elim ((by decide : ¬ Nat.Prime 237) hp))
  have h43 := split_prime (n := 8588349) (s := 17005248) (p := 235) (r := 2) (by decide) h42 (fun hp => False.elim ((by decide : ¬ Nat.Prime 235) hp))
  have h44 := split_prime (n := 8588349) (s := 17005248) (p := 233) (r := 2) (by decide) h43 (fun _ => h26)
  have h45 := split_prime (n := 8588349) (s := 17005248) (p := 231) (r := 2) (by decide) h44 (fun hp => False.elim ((by decide : ¬ Nat.Prime 231) hp))
  have h46 := split_prime (n := 8588349) (s := 17005248) (p := 229) (r := 2) (by decide) h45 (fun _ => h25)
  have h47 := split_prime (n := 8588349) (s := 17005248) (p := 227) (r := 2) (by decide) h46 (fun _ => h24)
  have h48 := split_prime (n := 8588349) (s := 17005248) (p := 225) (r := 2) (by decide) h47 (fun hp => False.elim ((by decide : ¬ Nat.Prime 225) hp))
  have h49 := split_prime (n := 8588349) (s := 17005248) (p := 223) (r := 2) (by decide) h48 (fun _ => h23)
  have h50 := split_prime (n := 8588349) (s := 17005248) (p := 221) (r := 2) (by decide) h49 (fun hp => False.elim ((by decide : ¬ Nat.Prime 221) hp))
  have h51 := split_prime (n := 8588349) (s := 17005248) (p := 219) (r := 2) (by decide) h50 (fun hp => False.elim ((by decide : ¬ Nat.Prime 219) hp))
  have h52 := split_prime (n := 8588349) (s := 17005248) (p := 217) (r := 2) (by decide) h51 (fun hp => False.elim ((by decide : ¬ Nat.Prime 217) hp))
  have h53 := split_prime (n := 8588349) (s := 17005248) (p := 215) (r := 2) (by decide) h52 (fun hp => False.elim ((by decide : ¬ Nat.Prime 215) hp))
  have h54 := split_prime (n := 8588349) (s := 17005248) (p := 213) (r := 2) (by decide) h53 (fun hp => False.elim ((by decide : ¬ Nat.Prime 213) hp))
  have h55 := split_prime (n := 8588349) (s := 17005248) (p := 211) (r := 2) (by decide) h54 (fun _ => h22)
  have h56 := split_prime (n := 8588349) (s := 17005248) (p := 209) (r := 2) (by decide) h55 (fun hp => False.elim ((by decide : ¬ Nat.Prime 209) hp))
  have h57 := split_prime (n := 8588349) (s := 17005248) (p := 207) (r := 2) (by decide) h56 (fun hp => False.elim ((by decide : ¬ Nat.Prime 207) hp))
  have h58 := split_prime (n := 8588349) (s := 17005248) (p := 205) (r := 2) (by decide) h57 (fun hp => False.elim ((by decide : ¬ Nat.Prime 205) hp))
  have h59 := split_prime (n := 8588349) (s := 17005248) (p := 203) (r := 2) (by decide) h58 (fun hp => False.elim ((by decide : ¬ Nat.Prime 203) hp))
  have h60 := split_prime (n := 8588349) (s := 17005248) (p := 201) (r := 2) (by decide) h59 (fun hp => False.elim ((by decide : ¬ Nat.Prime 201) hp))
  have h61 := split_prime (n := 8588349) (s := 17005248) (p := 199) (r := 2) (by decide) h60 (fun _ => h21)
  have h62 := split_prime (n := 8588349) (s := 17005248) (p := 197) (r := 2) (by decide) h61 (fun _ => h20)
  have h63 := split_prime (n := 8588349) (s := 17005248) (p := 195) (r := 2) (by decide) h62 (fun hp => False.elim ((by decide : ¬ Nat.Prime 195) hp))
  have h64 := split_prime (n := 8588349) (s := 17005248) (p := 193) (r := 2) (by decide) h63 (fun _ => h19)
  have h65 := split_prime (n := 8588349) (s := 17005248) (p := 191) (r := 2) (by decide) h64 (fun _ => h18)
  have h66 := split_prime (n := 8588349) (s := 17005248) (p := 189) (r := 2) (by decide) h65 (fun hp => False.elim ((by decide : ¬ Nat.Prime 189) hp))
  have h67 := split_prime (n := 8588349) (s := 17005248) (p := 187) (r := 2) (by decide) h66 (fun hp => False.elim ((by decide : ¬ Nat.Prime 187) hp))
  have h68 := split_prime (n := 8588349) (s := 17005248) (p := 185) (r := 2) (by decide) h67 (fun hp => False.elim ((by decide : ¬ Nat.Prime 185) hp))
  have h69 := split_prime (n := 8588349) (s := 17005248) (p := 183) (r := 2) (by decide) h68 (fun hp => False.elim ((by decide : ¬ Nat.Prime 183) hp))
  have h70 := split_prime (n := 8588349) (s := 17005248) (p := 181) (r := 2) (by decide) h69 (fun _ => h17)
  have h71 := split_prime (n := 8588349) (s := 17005248) (p := 179) (r := 2) (by decide) h70 (fun _ => h16)
  have h72 := split_prime (n := 8588349) (s := 17005248) (p := 177) (r := 2) (by decide) h71 (fun hp => False.elim ((by decide : ¬ Nat.Prime 177) hp))
  have h73 := split_prime (n := 8588349) (s := 17005248) (p := 175) (r := 2) (by decide) h72 (fun hp => False.elim ((by decide : ¬ Nat.Prime 175) hp))
  have h74 := split_prime (n := 8588349) (s := 17005248) (p := 173) (r := 2) (by decide) h73 (fun _ => h15)
  have h75 := split_prime (n := 8588349) (s := 17005248) (p := 171) (r := 2) (by decide) h74 (fun hp => False.elim ((by decide : ¬ Nat.Prime 171) hp))
  have h76 := split_prime (n := 8588349) (s := 17005248) (p := 169) (r := 2) (by decide) h75 (fun hp => False.elim ((by decide : ¬ Nat.Prime 169) hp))
  have h77 := split_prime (n := 8588349) (s := 17005248) (p := 167) (r := 2) (by decide) h76 (fun _ => h14)
  have h78 := split_prime (n := 8588349) (s := 17005248) (p := 165) (r := 2) (by decide) h77 (fun hp => False.elim ((by decide : ¬ Nat.Prime 165) hp))
  have h79 := split_prime (n := 8588349) (s := 17005248) (p := 163) (r := 2) (by decide) h78 (fun _ => h13)
  have h80 := split_prime (n := 8588349) (s := 17005248) (p := 161) (r := 2) (by decide) h79 (fun hp => False.elim ((by decide : ¬ Nat.Prime 161) hp))
  have h81 := split_prime (n := 8588349) (s := 17005248) (p := 159) (r := 2) (by decide) h80 (fun hp => False.elim ((by decide : ¬ Nat.Prime 159) hp))
  have h82 := split_prime (n := 8588349) (s := 17005248) (p := 157) (r := 2) (by decide) h81 (fun _ => h12)
  have h83 := split_prime (n := 8588349) (s := 17005248) (p := 155) (r := 2) (by decide) h82 (fun hp => False.elim ((by decide : ¬ Nat.Prime 155) hp))
  have h84 := split_prime (n := 8588349) (s := 17005248) (p := 153) (r := 2) (by decide) h83 (fun hp => False.elim ((by decide : ¬ Nat.Prime 153) hp))
  have h85 := split_prime (n := 8588349) (s := 17005248) (p := 151) (r := 2) (by decide) h84 (fun _ => h11)
  have h86 := split_prime (n := 8588349) (s := 17005248) (p := 149) (r := 2) (by decide) h85 (fun _ => h10)
  have h87 := split_prime (n := 8588349) (s := 17005248) (p := 147) (r := 2) (by decide) h86 (fun hp => False.elim ((by decide : ¬ Nat.Prime 147) hp))
  have h88 := split_prime (n := 8588349) (s := 17005248) (p := 145) (r := 2) (by decide) h87 (fun hp => False.elim ((by decide : ¬ Nat.Prime 145) hp))
  have h89 := split_prime (n := 8588349) (s := 17005248) (p := 143) (r := 2) (by decide) h88 (fun hp => False.elim ((by decide : ¬ Nat.Prime 143) hp))
  have h90 := split_prime (n := 8588349) (s := 17005248) (p := 141) (r := 2) (by decide) h89 (fun hp => False.elim ((by decide : ¬ Nat.Prime 141) hp))
  have h91 := split_prime (n := 8588349) (s := 17005248) (p := 139) (r := 2) (by decide) h90 (fun _ => h9)
  have h92 := split_prime (n := 8588349) (s := 17005248) (p := 137) (r := 2) (by decide) h91 (fun _ => h8)
  have h93 := split_prime (n := 8588349) (s := 17005248) (p := 135) (r := 2) (by decide) h92 (fun hp => False.elim ((by decide : ¬ Nat.Prime 135) hp))
  have h94 := split_prime (n := 8588349) (s := 17005248) (p := 133) (r := 2) (by decide) h93 (fun hp => False.elim ((by decide : ¬ Nat.Prime 133) hp))
  have h95 := split_prime (n := 8588349) (s := 17005248) (p := 131) (r := 2) (by decide) h94 (fun _ => h7)
  have h96 := split_prime (n := 8588349) (s := 17005248) (p := 129) (r := 2) (by decide) h95 (fun hp => False.elim ((by decide : ¬ Nat.Prime 129) hp))
  have h97 := split_prime (n := 8588349) (s := 17005248) (p := 127) (r := 2) (by decide) h96 (fun _ => h6)
  have h98 := split_prime (n := 8588349) (s := 17005248) (p := 125) (r := 2) (by decide) h97 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h99 := split_prime (n := 8588349) (s := 17005248) (p := 123) (r := 2) (by decide) h98 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h100 := split_prime (n := 8588349) (s := 17005248) (p := 121) (r := 2) (by decide) h99 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h101 := split_prime (n := 8588349) (s := 17005248) (p := 119) (r := 2) (by decide) h100 (fun hp => False.elim ((by decide : ¬ Nat.Prime 119) hp))
  have h102 := split_prime (n := 8588349) (s := 17005248) (p := 117) (r := 2) (by decide) h101 (fun hp => False.elim ((by decide : ¬ Nat.Prime 117) hp))
  have h103 := split_prime (n := 8588349) (s := 17005248) (p := 115) (r := 2) (by decide) h102 (fun hp => False.elim ((by decide : ¬ Nat.Prime 115) hp))
  have h104 := split_prime (n := 8588349) (s := 17005248) (p := 113) (r := 2) (by decide) h103 (fun _ => h5)
  have h105 := split_prime (n := 8588349) (s := 17005248) (p := 111) (r := 2) (by decide) h104 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h106 := split_prime (n := 8588349) (s := 17005248) (p := 109) (r := 2) (by decide) h105 (fun _ => h4)
  have h107 := split_prime (n := 8588349) (s := 17005248) (p := 107) (r := 2) (by decide) h106 (fun _ => h3)
  have h108 := split_prime (n := 8588349) (s := 17005248) (p := 105) (r := 2) (by decide) h107 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h109 := split_prime (n := 8588349) (s := 17005248) (p := 103) (r := 2) (by decide) h108 (fun _ => h2)
  have h110 := split_prime (n := 8588349) (s := 17005248) (p := 101) (r := 2) (by decide) h109 (fun _ => h1)
  have h111 := split_jump (n := 8588349) (s := 17005248) (p := 19) (B := 99) (r := 2) (by decide) (by decide) h110
  have h112 := power 505197 944736 17 2 3 (by decide +kernel)
  have h113 := split_power (n := 505197) (s := 944736) (p := 17) (e := 1) (r := 3) h111 h112
  have h114 := power 9598743 18894720 67 1 2 (by decide +kernel)
  have h115 := power 9598743 18894720 71 1 2 (by decide +kernel)
  have h116 := power 9598743 18894720 73 1 2 (by decide +kernel)
  have h117 := power 758300697 1511577600 307 1 1 (by decide +kernel)
  have h118 := power 758300697 1511577600 311 1 1 (by decide +kernel)
  have h119 := power 758300697 1511577600 313 1 1 (by decide +kernel)
  have h120 := power 758300697 1511577600 317 1 1 (by decide +kernel)
  have h121 := power 758300697 1511577600 331 1 1 (by decide +kernel)
  have h122 := power 758300697 1511577600 337 1 1 (by decide +kernel)
  have h123 := power 758300697 1511577600 347 1 1 (by decide +kernel)
  have h124 := power 758300697 1511577600 349 1 1 (by decide +kernel)
  have h125 := power 758300697 1511577600 353 1 1 (by decide +kernel)
  have h126 := power 758300697 1511577600 359 1 1 (by decide +kernel)
  have h127 := power 758300697 1511577600 367 1 1 (by decide +kernel)
  have h128 := power 758300697 1511577600 373 1 1 (by decide +kernel)
  have h129 := power 758300697 1511577600 379 1 1 (by decide +kernel)
  have h130 := power 758300697 1511577600 383 1 1 (by decide +kernel)
  have h131 := power 758300697 1511577600 389 1 1 (by decide +kernel)
  have h132 := power 758300697 1511577600 397 1 1 (by decide +kernel)
  have h133 := power 758300697 1511577600 401 1 1 (by decide +kernel)
  have h134 := power 758300697 1511577600 409 1 1 (by decide +kernel)
  have h135 := power 758300697 1511577600 419 1 1 (by decide +kernel)
  have h136 := power 758300697 1511577600 421 1 1 (by decide +kernel)
  have h137 := power 758300697 1511577600 431 1 1 (by decide +kernel)
  have h138 := power 758300697 1511577600 433 1 1 (by decide +kernel)
  have h139 := power 758300697 1511577600 439 1 1 (by decide +kernel)
  have h140 := power 758300697 1511577600 443 1 1 (by decide +kernel)
  have h141 := power 758300697 1511577600 449 1 1 (by decide +kernel)
  have h142 := power 758300697 1511577600 457 1 1 (by decide +kernel)
  have h143 := power 758300697 1511577600 461 1 1 (by decide +kernel)
  have h144 := power 758300697 1511577600 463 1 1 (by decide +kernel)
  have h145 := power 758300697 1511577600 467 1 1 (by decide +kernel)
  have h146 := power 758300697 1511577600 479 1 1 (by decide +kernel)
  have h147 := power 758300697 1511577600 487 1 1 (by decide +kernel)
  have h148 := power 758300697 1511577600 491 1 1 (by decide +kernel)
  have h149 := power 758300697 1511577600 499 1 1 (by decide +kernel)
  have h150 := power 758300697 1511577600 503 1 1 (by decide +kernel)
  have h151 := power 758300697 1511577600 509 1 1 (by decide +kernel)
  have h152 := power 758300697 1511577600 521 1 1 (by decide +kernel)
  have h153 := power 758300697 1511577600 523 1 1 (by decide +kernel)
  have h154 := power 758300697 1511577600 541 1 1 (by decide +kernel)
  have h155 := scan 758300697 1511577600 543 2 (by decide +kernel)
  have h156 := split_prime (n := 758300697) (s := 1511577600) (p := 541) (r := 1) (by decide) h155 (fun _ => h154)
  have h157 := split_prime (n := 758300697) (s := 1511577600) (p := 539) (r := 1) (by decide) h156 (fun hp => False.elim ((by decide : ¬ Nat.Prime 539) hp))
  have h158 := split_prime (n := 758300697) (s := 1511577600) (p := 537) (r := 1) (by decide) h157 (fun hp => False.elim ((by decide : ¬ Nat.Prime 537) hp))
  have h159 := split_prime (n := 758300697) (s := 1511577600) (p := 535) (r := 1) (by decide) h158 (fun hp => False.elim ((by decide : ¬ Nat.Prime 535) hp))
  have h160 := split_prime (n := 758300697) (s := 1511577600) (p := 533) (r := 1) (by decide) h159 (fun hp => False.elim ((by decide : ¬ Nat.Prime 533) hp))
  have h161 := split_prime (n := 758300697) (s := 1511577600) (p := 531) (r := 1) (by decide) h160 (fun hp => False.elim ((by decide : ¬ Nat.Prime 531) hp))
  have h162 := split_prime (n := 758300697) (s := 1511577600) (p := 529) (r := 1) (by decide) h161 (fun hp => False.elim ((by decide : ¬ Nat.Prime 529) hp))
  have h163 := split_prime (n := 758300697) (s := 1511577600) (p := 527) (r := 1) (by decide) h162 (fun hp => False.elim ((by decide : ¬ Nat.Prime 527) hp))
  have h164 := split_prime (n := 758300697) (s := 1511577600) (p := 525) (r := 1) (by decide) h163 (fun hp => False.elim ((by decide : ¬ Nat.Prime 525) hp))
  have h165 := split_prime (n := 758300697) (s := 1511577600) (p := 523) (r := 1) (by decide) h164 (fun _ => h153)
  have h166 := split_prime (n := 758300697) (s := 1511577600) (p := 521) (r := 1) (by decide) h165 (fun _ => h152)
  have h167 := split_prime (n := 758300697) (s := 1511577600) (p := 519) (r := 1) (by decide) h166 (fun hp => False.elim ((by decide : ¬ Nat.Prime 519) hp))
  have h168 := split_prime (n := 758300697) (s := 1511577600) (p := 517) (r := 1) (by decide) h167 (fun hp => False.elim ((by decide : ¬ Nat.Prime 517) hp))
  have h169 := split_prime (n := 758300697) (s := 1511577600) (p := 515) (r := 1) (by decide) h168 (fun hp => False.elim ((by decide : ¬ Nat.Prime 515) hp))
  have h170 := split_prime (n := 758300697) (s := 1511577600) (p := 513) (r := 1) (by decide) h169 (fun hp => False.elim ((by decide : ¬ Nat.Prime 513) hp))
  have h171 := split_prime (n := 758300697) (s := 1511577600) (p := 511) (r := 1) (by decide) h170 (fun hp => False.elim ((by decide : ¬ Nat.Prime 511) hp))
  have h172 := split_prime (n := 758300697) (s := 1511577600) (p := 509) (r := 1) (by decide) h171 (fun _ => h151)
  have h173 := split_prime (n := 758300697) (s := 1511577600) (p := 507) (r := 1) (by decide) h172 (fun hp => False.elim ((by decide : ¬ Nat.Prime 507) hp))
  have h174 := split_prime (n := 758300697) (s := 1511577600) (p := 505) (r := 1) (by decide) h173 (fun hp => False.elim ((by decide : ¬ Nat.Prime 505) hp))
  have h175 := split_prime (n := 758300697) (s := 1511577600) (p := 503) (r := 1) (by decide) h174 (fun _ => h150)
  have h176 := split_prime (n := 758300697) (s := 1511577600) (p := 501) (r := 1) (by decide) h175 (fun hp => False.elim ((by decide : ¬ Nat.Prime 501) hp))
  have h177 := split_prime (n := 758300697) (s := 1511577600) (p := 499) (r := 1) (by decide) h176 (fun _ => h149)
  have h178 := split_prime (n := 758300697) (s := 1511577600) (p := 497) (r := 1) (by decide) h177 (fun hp => False.elim ((by decide : ¬ Nat.Prime 497) hp))
  have h179 := split_prime (n := 758300697) (s := 1511577600) (p := 495) (r := 1) (by decide) h178 (fun hp => False.elim ((by decide : ¬ Nat.Prime 495) hp))
  have h180 := split_prime (n := 758300697) (s := 1511577600) (p := 493) (r := 1) (by decide) h179 (fun hp => False.elim ((by decide : ¬ Nat.Prime 493) hp))
  have h181 := split_prime (n := 758300697) (s := 1511577600) (p := 491) (r := 1) (by decide) h180 (fun _ => h148)
  have h182 := split_prime (n := 758300697) (s := 1511577600) (p := 489) (r := 1) (by decide) h181 (fun hp => False.elim ((by decide : ¬ Nat.Prime 489) hp))
  have h183 := split_prime (n := 758300697) (s := 1511577600) (p := 487) (r := 1) (by decide) h182 (fun _ => h147)
  have h184 := split_prime (n := 758300697) (s := 1511577600) (p := 485) (r := 1) (by decide) h183 (fun hp => False.elim ((by decide : ¬ Nat.Prime 485) hp))
  have h185 := split_prime (n := 758300697) (s := 1511577600) (p := 483) (r := 1) (by decide) h184 (fun hp => False.elim ((by decide : ¬ Nat.Prime 483) hp))
  have h186 := split_prime (n := 758300697) (s := 1511577600) (p := 481) (r := 1) (by decide) h185 (fun hp => False.elim ((by decide : ¬ Nat.Prime 481) hp))
  have h187 := split_prime (n := 758300697) (s := 1511577600) (p := 479) (r := 1) (by decide) h186 (fun _ => h146)
  have h188 := split_prime (n := 758300697) (s := 1511577600) (p := 477) (r := 1) (by decide) h187 (fun hp => False.elim ((by decide : ¬ Nat.Prime 477) hp))
  have h189 := split_prime (n := 758300697) (s := 1511577600) (p := 475) (r := 1) (by decide) h188 (fun hp => False.elim ((by decide : ¬ Nat.Prime 475) hp))
  have h190 := split_prime (n := 758300697) (s := 1511577600) (p := 473) (r := 1) (by decide) h189 (fun hp => False.elim ((by decide : ¬ Nat.Prime 473) hp))
  have h191 := split_prime (n := 758300697) (s := 1511577600) (p := 471) (r := 1) (by decide) h190 (fun hp => False.elim ((by decide : ¬ Nat.Prime 471) hp))
  have h192 := split_prime (n := 758300697) (s := 1511577600) (p := 469) (r := 1) (by decide) h191 (fun hp => False.elim ((by decide : ¬ Nat.Prime 469) hp))
  have h193 := split_prime (n := 758300697) (s := 1511577600) (p := 467) (r := 1) (by decide) h192 (fun _ => h145)
  have h194 := split_prime (n := 758300697) (s := 1511577600) (p := 465) (r := 1) (by decide) h193 (fun hp => False.elim ((by decide : ¬ Nat.Prime 465) hp))
  have h195 := split_prime (n := 758300697) (s := 1511577600) (p := 463) (r := 1) (by decide) h194 (fun _ => h144)
  have h196 := split_prime (n := 758300697) (s := 1511577600) (p := 461) (r := 1) (by decide) h195 (fun _ => h143)
  have h197 := split_prime (n := 758300697) (s := 1511577600) (p := 459) (r := 1) (by decide) h196 (fun hp => False.elim ((by decide : ¬ Nat.Prime 459) hp))
  have h198 := split_prime (n := 758300697) (s := 1511577600) (p := 457) (r := 1) (by decide) h197 (fun _ => h142)
  have h199 := split_prime (n := 758300697) (s := 1511577600) (p := 455) (r := 1) (by decide) h198 (fun hp => False.elim ((by decide : ¬ Nat.Prime 455) hp))
  have h200 := split_prime (n := 758300697) (s := 1511577600) (p := 453) (r := 1) (by decide) h199 (fun hp => False.elim ((by decide : ¬ Nat.Prime 453) hp))
  have h201 := split_prime (n := 758300697) (s := 1511577600) (p := 451) (r := 1) (by decide) h200 (fun hp => False.elim ((by decide : ¬ Nat.Prime 451) hp))
  have h202 := split_prime (n := 758300697) (s := 1511577600) (p := 449) (r := 1) (by decide) h201 (fun _ => h141)
  have h203 := split_prime (n := 758300697) (s := 1511577600) (p := 447) (r := 1) (by decide) h202 (fun hp => False.elim ((by decide : ¬ Nat.Prime 447) hp))
  have h204 := split_prime (n := 758300697) (s := 1511577600) (p := 445) (r := 1) (by decide) h203 (fun hp => False.elim ((by decide : ¬ Nat.Prime 445) hp))
  have h205 := split_prime (n := 758300697) (s := 1511577600) (p := 443) (r := 1) (by decide) h204 (fun _ => h140)
  have h206 := split_prime (n := 758300697) (s := 1511577600) (p := 441) (r := 1) (by decide) h205 (fun hp => False.elim ((by decide : ¬ Nat.Prime 441) hp))
  have h207 := split_prime (n := 758300697) (s := 1511577600) (p := 439) (r := 1) (by decide) h206 (fun _ => h139)
  have h208 := split_prime (n := 758300697) (s := 1511577600) (p := 437) (r := 1) (by decide) h207 (fun hp => False.elim ((by decide : ¬ Nat.Prime 437) hp))
  have h209 := split_prime (n := 758300697) (s := 1511577600) (p := 435) (r := 1) (by decide) h208 (fun hp => False.elim ((by decide : ¬ Nat.Prime 435) hp))
  have h210 := split_prime (n := 758300697) (s := 1511577600) (p := 433) (r := 1) (by decide) h209 (fun _ => h138)
  have h211 := split_prime (n := 758300697) (s := 1511577600) (p := 431) (r := 1) (by decide) h210 (fun _ => h137)
  have h212 := split_prime (n := 758300697) (s := 1511577600) (p := 429) (r := 1) (by decide) h211 (fun hp => False.elim ((by decide : ¬ Nat.Prime 429) hp))
  have h213 := split_prime (n := 758300697) (s := 1511577600) (p := 427) (r := 1) (by decide) h212 (fun hp => False.elim ((by decide : ¬ Nat.Prime 427) hp))
  have h214 := split_prime (n := 758300697) (s := 1511577600) (p := 425) (r := 1) (by decide) h213 (fun hp => False.elim ((by decide : ¬ Nat.Prime 425) hp))
  have h215 := split_prime (n := 758300697) (s := 1511577600) (p := 423) (r := 1) (by decide) h214 (fun hp => False.elim ((by decide : ¬ Nat.Prime 423) hp))
  have h216 := split_prime (n := 758300697) (s := 1511577600) (p := 421) (r := 1) (by decide) h215 (fun _ => h136)
  have h217 := split_prime (n := 758300697) (s := 1511577600) (p := 419) (r := 1) (by decide) h216 (fun _ => h135)
  have h218 := split_prime (n := 758300697) (s := 1511577600) (p := 417) (r := 1) (by decide) h217 (fun hp => False.elim ((by decide : ¬ Nat.Prime 417) hp))
  have h219 := split_prime (n := 758300697) (s := 1511577600) (p := 415) (r := 1) (by decide) h218 (fun hp => False.elim ((by decide : ¬ Nat.Prime 415) hp))
  have h220 := split_prime (n := 758300697) (s := 1511577600) (p := 413) (r := 1) (by decide) h219 (fun hp => False.elim ((by decide : ¬ Nat.Prime 413) hp))
  have h221 := split_prime (n := 758300697) (s := 1511577600) (p := 411) (r := 1) (by decide) h220 (fun hp => False.elim ((by decide : ¬ Nat.Prime 411) hp))
  have h222 := split_prime (n := 758300697) (s := 1511577600) (p := 409) (r := 1) (by decide) h221 (fun _ => h134)
  have h223 := split_prime (n := 758300697) (s := 1511577600) (p := 407) (r := 1) (by decide) h222 (fun hp => False.elim ((by decide : ¬ Nat.Prime 407) hp))
  have h224 := split_prime (n := 758300697) (s := 1511577600) (p := 405) (r := 1) (by decide) h223 (fun hp => False.elim ((by decide : ¬ Nat.Prime 405) hp))
  have h225 := split_prime (n := 758300697) (s := 1511577600) (p := 403) (r := 1) (by decide) h224 (fun hp => False.elim ((by decide : ¬ Nat.Prime 403) hp))
  have h226 := split_prime (n := 758300697) (s := 1511577600) (p := 401) (r := 1) (by decide) h225 (fun _ => h133)
  have h227 := split_prime (n := 758300697) (s := 1511577600) (p := 399) (r := 1) (by decide) h226 (fun hp => False.elim ((by decide : ¬ Nat.Prime 399) hp))
  have h228 := split_prime (n := 758300697) (s := 1511577600) (p := 397) (r := 1) (by decide) h227 (fun _ => h132)
  have h229 := split_prime (n := 758300697) (s := 1511577600) (p := 395) (r := 1) (by decide) h228 (fun hp => False.elim ((by decide : ¬ Nat.Prime 395) hp))
  have h230 := split_prime (n := 758300697) (s := 1511577600) (p := 393) (r := 1) (by decide) h229 (fun hp => False.elim ((by decide : ¬ Nat.Prime 393) hp))
  have h231 := split_prime (n := 758300697) (s := 1511577600) (p := 391) (r := 1) (by decide) h230 (fun hp => False.elim ((by decide : ¬ Nat.Prime 391) hp))
  have h232 := split_prime (n := 758300697) (s := 1511577600) (p := 389) (r := 1) (by decide) h231 (fun _ => h131)
  have h233 := split_prime (n := 758300697) (s := 1511577600) (p := 387) (r := 1) (by decide) h232 (fun hp => False.elim ((by decide : ¬ Nat.Prime 387) hp))
  have h234 := split_prime (n := 758300697) (s := 1511577600) (p := 385) (r := 1) (by decide) h233 (fun hp => False.elim ((by decide : ¬ Nat.Prime 385) hp))
  have h235 := split_prime (n := 758300697) (s := 1511577600) (p := 383) (r := 1) (by decide) h234 (fun _ => h130)
  have h236 := split_prime (n := 758300697) (s := 1511577600) (p := 381) (r := 1) (by decide) h235 (fun hp => False.elim ((by decide : ¬ Nat.Prime 381) hp))
  have h237 := split_prime (n := 758300697) (s := 1511577600) (p := 379) (r := 1) (by decide) h236 (fun _ => h129)
  have h238 := split_prime (n := 758300697) (s := 1511577600) (p := 377) (r := 1) (by decide) h237 (fun hp => False.elim ((by decide : ¬ Nat.Prime 377) hp))
  have h239 := split_prime (n := 758300697) (s := 1511577600) (p := 375) (r := 1) (by decide) h238 (fun hp => False.elim ((by decide : ¬ Nat.Prime 375) hp))
  have h240 := split_prime (n := 758300697) (s := 1511577600) (p := 373) (r := 1) (by decide) h239 (fun _ => h128)
  have h241 := split_prime (n := 758300697) (s := 1511577600) (p := 371) (r := 1) (by decide) h240 (fun hp => False.elim ((by decide : ¬ Nat.Prime 371) hp))
  have h242 := split_prime (n := 758300697) (s := 1511577600) (p := 369) (r := 1) (by decide) h241 (fun hp => False.elim ((by decide : ¬ Nat.Prime 369) hp))
  have h243 := split_prime (n := 758300697) (s := 1511577600) (p := 367) (r := 1) (by decide) h242 (fun _ => h127)
  have h244 := split_prime (n := 758300697) (s := 1511577600) (p := 365) (r := 1) (by decide) h243 (fun hp => False.elim ((by decide : ¬ Nat.Prime 365) hp))
  have h245 := split_prime (n := 758300697) (s := 1511577600) (p := 363) (r := 1) (by decide) h244 (fun hp => False.elim ((by decide : ¬ Nat.Prime 363) hp))
  have h246 := split_prime (n := 758300697) (s := 1511577600) (p := 361) (r := 1) (by decide) h245 (fun hp => False.elim ((by decide : ¬ Nat.Prime 361) hp))
  have h247 := split_prime (n := 758300697) (s := 1511577600) (p := 359) (r := 1) (by decide) h246 (fun _ => h126)
  have h248 := split_prime (n := 758300697) (s := 1511577600) (p := 357) (r := 1) (by decide) h247 (fun hp => False.elim ((by decide : ¬ Nat.Prime 357) hp))
  have h249 := split_prime (n := 758300697) (s := 1511577600) (p := 355) (r := 1) (by decide) h248 (fun hp => False.elim ((by decide : ¬ Nat.Prime 355) hp))
  have h250 := split_prime (n := 758300697) (s := 1511577600) (p := 353) (r := 1) (by decide) h249 (fun _ => h125)
  have h251 := split_prime (n := 758300697) (s := 1511577600) (p := 351) (r := 1) (by decide) h250 (fun hp => False.elim ((by decide : ¬ Nat.Prime 351) hp))
  have h252 := split_prime (n := 758300697) (s := 1511577600) (p := 349) (r := 1) (by decide) h251 (fun _ => h124)
  have h253 := split_prime (n := 758300697) (s := 1511577600) (p := 347) (r := 1) (by decide) h252 (fun _ => h123)
  have h254 := split_prime (n := 758300697) (s := 1511577600) (p := 345) (r := 1) (by decide) h253 (fun hp => False.elim ((by decide : ¬ Nat.Prime 345) hp))
  have h255 := split_prime (n := 758300697) (s := 1511577600) (p := 343) (r := 1) (by decide) h254 (fun hp => False.elim ((by decide : ¬ Nat.Prime 343) hp))
  have h256 := split_prime (n := 758300697) (s := 1511577600) (p := 341) (r := 1) (by decide) h255 (fun hp => False.elim ((by decide : ¬ Nat.Prime 341) hp))
  have h257 := split_prime (n := 758300697) (s := 1511577600) (p := 339) (r := 1) (by decide) h256 (fun hp => False.elim ((by decide : ¬ Nat.Prime 339) hp))
  have h258 := split_prime (n := 758300697) (s := 1511577600) (p := 337) (r := 1) (by decide) h257 (fun _ => h122)
  have h259 := split_prime (n := 758300697) (s := 1511577600) (p := 335) (r := 1) (by decide) h258 (fun hp => False.elim ((by decide : ¬ Nat.Prime 335) hp))
  have h260 := split_prime (n := 758300697) (s := 1511577600) (p := 333) (r := 1) (by decide) h259 (fun hp => False.elim ((by decide : ¬ Nat.Prime 333) hp))
  have h261 := split_prime (n := 758300697) (s := 1511577600) (p := 331) (r := 1) (by decide) h260 (fun _ => h121)
  have h262 := split_prime (n := 758300697) (s := 1511577600) (p := 329) (r := 1) (by decide) h261 (fun hp => False.elim ((by decide : ¬ Nat.Prime 329) hp))
  have h263 := split_prime (n := 758300697) (s := 1511577600) (p := 327) (r := 1) (by decide) h262 (fun hp => False.elim ((by decide : ¬ Nat.Prime 327) hp))
  have h264 := split_prime (n := 758300697) (s := 1511577600) (p := 325) (r := 1) (by decide) h263 (fun hp => False.elim ((by decide : ¬ Nat.Prime 325) hp))
  have h265 := split_prime (n := 758300697) (s := 1511577600) (p := 323) (r := 1) (by decide) h264 (fun hp => False.elim ((by decide : ¬ Nat.Prime 323) hp))
  have h266 := split_prime (n := 758300697) (s := 1511577600) (p := 321) (r := 1) (by decide) h265 (fun hp => False.elim ((by decide : ¬ Nat.Prime 321) hp))
  have h267 := split_prime (n := 758300697) (s := 1511577600) (p := 319) (r := 1) (by decide) h266 (fun hp => False.elim ((by decide : ¬ Nat.Prime 319) hp))
  have h268 := split_prime (n := 758300697) (s := 1511577600) (p := 317) (r := 1) (by decide) h267 (fun _ => h120)
  have h269 := split_prime (n := 758300697) (s := 1511577600) (p := 315) (r := 1) (by decide) h268 (fun hp => False.elim ((by decide : ¬ Nat.Prime 315) hp))
  have h270 := split_prime (n := 758300697) (s := 1511577600) (p := 313) (r := 1) (by decide) h269 (fun _ => h119)
  have h271 := split_prime (n := 758300697) (s := 1511577600) (p := 311) (r := 1) (by decide) h270 (fun _ => h118)
  have h272 := split_prime (n := 758300697) (s := 1511577600) (p := 309) (r := 1) (by decide) h271 (fun hp => False.elim ((by decide : ¬ Nat.Prime 309) hp))
  have h273 := split_prime (n := 758300697) (s := 1511577600) (p := 307) (r := 1) (by decide) h272 (fun _ => h117)
  have h274 := split_prime (n := 758300697) (s := 1511577600) (p := 305) (r := 1) (by decide) h273 (fun hp => False.elim ((by decide : ¬ Nat.Prime 305) hp))
  have h275 := split_prime (n := 758300697) (s := 1511577600) (p := 303) (r := 1) (by decide) h274 (fun hp => False.elim ((by decide : ¬ Nat.Prime 303) hp))
  have h276 := split_prime (n := 758300697) (s := 1511577600) (p := 301) (r := 1) (by decide) h275 (fun hp => False.elim ((by decide : ¬ Nat.Prime 301) hp))
  have h277 := split_jump (n := 758300697) (s := 1511577600) (p := 81) (B := 299) (r := 1) (by decide) (by decide) h276
  have h278 := power 9598743 18894720 79 2 2 (by decide +kernel)
  have h279 := split_power (n := 9598743) (s := 18894720) (p := 79) (e := 1) (r := 2) h277 h278
  have h280 := power 9598743 18894720 83 1 2 (by decide +kernel)
  have h281 := power 9598743 18894720 89 1 2 (by decide +kernel)
  have h282 := power 9598743 18894720 97 1 2 (by decide +kernel)
  have h283 := power 9598743 18894720 101 1 2 (by decide +kernel)
  have h284 := power 9598743 18894720 103 1 2 (by decide +kernel)
  have h285 := power 9598743 18894720 107 1 2 (by decide +kernel)
  have h286 := power 9598743 18894720 109 1 2 (by decide +kernel)
  have h287 := power 9598743 18894720 113 1 2 (by decide +kernel)
  have h288 := power 9598743 18894720 127 1 2 (by decide +kernel)
  have h289 := power 9598743 18894720 131 1 2 (by decide +kernel)
  have h290 := power 9598743 18894720 137 1 2 (by decide +kernel)
  have h291 := power 9598743 18894720 139 1 2 (by decide +kernel)
  have h292 := power 9598743 18894720 149 1 2 (by decide +kernel)
  have h293 := power 9598743 18894720 151 1 2 (by decide +kernel)
  have h294 := power 9598743 18894720 157 1 2 (by decide +kernel)
  have h295 := scan 9598743 18894720 159 3 (by decide +kernel)
  have h296 := split_prime (n := 9598743) (s := 18894720) (p := 157) (r := 2) (by decide) h295 (fun _ => h294)
  have h297 := split_prime (n := 9598743) (s := 18894720) (p := 155) (r := 2) (by decide) h296 (fun hp => False.elim ((by decide : ¬ Nat.Prime 155) hp))
  have h298 := split_prime (n := 9598743) (s := 18894720) (p := 153) (r := 2) (by decide) h297 (fun hp => False.elim ((by decide : ¬ Nat.Prime 153) hp))
  have h299 := split_prime (n := 9598743) (s := 18894720) (p := 151) (r := 2) (by decide) h298 (fun _ => h293)
  have h300 := split_prime (n := 9598743) (s := 18894720) (p := 149) (r := 2) (by decide) h299 (fun _ => h292)
  have h301 := split_prime (n := 9598743) (s := 18894720) (p := 147) (r := 2) (by decide) h300 (fun hp => False.elim ((by decide : ¬ Nat.Prime 147) hp))
  have h302 := split_prime (n := 9598743) (s := 18894720) (p := 145) (r := 2) (by decide) h301 (fun hp => False.elim ((by decide : ¬ Nat.Prime 145) hp))
  have h303 := split_prime (n := 9598743) (s := 18894720) (p := 143) (r := 2) (by decide) h302 (fun hp => False.elim ((by decide : ¬ Nat.Prime 143) hp))
  have h304 := split_prime (n := 9598743) (s := 18894720) (p := 141) (r := 2) (by decide) h303 (fun hp => False.elim ((by decide : ¬ Nat.Prime 141) hp))
  have h305 := split_prime (n := 9598743) (s := 18894720) (p := 139) (r := 2) (by decide) h304 (fun _ => h291)
  have h306 := split_prime (n := 9598743) (s := 18894720) (p := 137) (r := 2) (by decide) h305 (fun _ => h290)
  have h307 := split_prime (n := 9598743) (s := 18894720) (p := 135) (r := 2) (by decide) h306 (fun hp => False.elim ((by decide : ¬ Nat.Prime 135) hp))
  have h308 := split_prime (n := 9598743) (s := 18894720) (p := 133) (r := 2) (by decide) h307 (fun hp => False.elim ((by decide : ¬ Nat.Prime 133) hp))
  have h309 := split_prime (n := 9598743) (s := 18894720) (p := 131) (r := 2) (by decide) h308 (fun _ => h289)
  have h310 := split_prime (n := 9598743) (s := 18894720) (p := 129) (r := 2) (by decide) h309 (fun hp => False.elim ((by decide : ¬ Nat.Prime 129) hp))
  have h311 := split_prime (n := 9598743) (s := 18894720) (p := 127) (r := 2) (by decide) h310 (fun _ => h288)
  have h312 := split_prime (n := 9598743) (s := 18894720) (p := 125) (r := 2) (by decide) h311 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h313 := split_prime (n := 9598743) (s := 18894720) (p := 123) (r := 2) (by decide) h312 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h314 := split_prime (n := 9598743) (s := 18894720) (p := 121) (r := 2) (by decide) h313 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h315 := split_prime (n := 9598743) (s := 18894720) (p := 119) (r := 2) (by decide) h314 (fun hp => False.elim ((by decide : ¬ Nat.Prime 119) hp))
  have h316 := split_prime (n := 9598743) (s := 18894720) (p := 117) (r := 2) (by decide) h315 (fun hp => False.elim ((by decide : ¬ Nat.Prime 117) hp))
  have h317 := split_prime (n := 9598743) (s := 18894720) (p := 115) (r := 2) (by decide) h316 (fun hp => False.elim ((by decide : ¬ Nat.Prime 115) hp))
  have h318 := split_prime (n := 9598743) (s := 18894720) (p := 113) (r := 2) (by decide) h317 (fun _ => h287)
  have h319 := split_prime (n := 9598743) (s := 18894720) (p := 111) (r := 2) (by decide) h318 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h320 := split_prime (n := 9598743) (s := 18894720) (p := 109) (r := 2) (by decide) h319 (fun _ => h286)
  have h321 := split_prime (n := 9598743) (s := 18894720) (p := 107) (r := 2) (by decide) h320 (fun _ => h285)
  have h322 := split_prime (n := 9598743) (s := 18894720) (p := 105) (r := 2) (by decide) h321 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h323 := split_prime (n := 9598743) (s := 18894720) (p := 103) (r := 2) (by decide) h322 (fun _ => h284)
  have h324 := split_prime (n := 9598743) (s := 18894720) (p := 101) (r := 2) (by decide) h323 (fun _ => h283)
  have h325 := split_prime (n := 9598743) (s := 18894720) (p := 99) (r := 2) (by decide) h324 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h326 := split_prime (n := 9598743) (s := 18894720) (p := 97) (r := 2) (by decide) h325 (fun _ => h282)
  have h327 := split_prime (n := 9598743) (s := 18894720) (p := 95) (r := 2) (by decide) h326 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h328 := split_prime (n := 9598743) (s := 18894720) (p := 93) (r := 2) (by decide) h327 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h329 := split_prime (n := 9598743) (s := 18894720) (p := 91) (r := 2) (by decide) h328 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h330 := split_prime (n := 9598743) (s := 18894720) (p := 89) (r := 2) (by decide) h329 (fun _ => h281)
  have h331 := split_prime (n := 9598743) (s := 18894720) (p := 87) (r := 2) (by decide) h330 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h332 := split_prime (n := 9598743) (s := 18894720) (p := 85) (r := 2) (by decide) h331 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h333 := split_prime (n := 9598743) (s := 18894720) (p := 83) (r := 2) (by decide) h332 (fun _ => h280)
  have h334 := split_prime (n := 9598743) (s := 18894720) (p := 81) (r := 2) (by decide) h333 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h335 := split_prime (n := 9598743) (s := 18894720) (p := 79) (r := 2) (by decide) h334 (fun _ => h279)
  have h336 := split_prime (n := 9598743) (s := 18894720) (p := 77) (r := 2) (by decide) h335 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h337 := split_prime (n := 9598743) (s := 18894720) (p := 75) (r := 2) (by decide) h336 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h338 := split_prime (n := 9598743) (s := 18894720) (p := 73) (r := 2) (by decide) h337 (fun _ => h116)
  have h339 := split_prime (n := 9598743) (s := 18894720) (p := 71) (r := 2) (by decide) h338 (fun _ => h115)
  have h340 := split_prime (n := 9598743) (s := 18894720) (p := 69) (r := 2) (by decide) h339 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h341 := split_prime (n := 9598743) (s := 18894720) (p := 67) (r := 2) (by decide) h340 (fun _ => h114)
  have h342 := split_prime (n := 9598743) (s := 18894720) (p := 65) (r := 2) (by decide) h341 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h343 := split_prime (n := 9598743) (s := 18894720) (p := 63) (r := 2) (by decide) h342 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h344 := split_jump (n := 9598743) (s := 18894720) (p := 21) (B := 61) (r := 2) (by decide) (by decide) h343
  have h345 := power 182376117 359944416 79 1 2 (by decide +kernel)
  have h346 := power 182376117 359944416 83 1 2 (by decide +kernel)
  have h347 := power 182376117 359944416 89 1 2 (by decide +kernel)
  have h348 := power 182376117 359944416 97 1 2 (by decide +kernel)
  have h349 := power 182376117 359944416 101 1 2 (by decide +kernel)
  have h350 := power 182376117 359944416 103 1 2 (by decide +kernel)
  have h351 := power 182376117 359944416 107 1 2 (by decide +kernel)
  have h352 := power 182376117 359944416 109 1 2 (by decide +kernel)
  have h353 := power 182376117 359944416 113 1 2 (by decide +kernel)
  have h354 := power 182376117 359944416 127 1 2 (by decide +kernel)
  have h355 := power 182376117 359944416 131 1 2 (by decide +kernel)
  have h356 := power 182376117 359944416 137 1 2 (by decide +kernel)
  have h357 := power 182376117 359944416 139 1 2 (by decide +kernel)
  have h358 := power 182376117 359944416 149 1 2 (by decide +kernel)
  have h359 := power 182376117 359944416 151 1 2 (by decide +kernel)
  have h360 := power 182376117 359944416 157 1 2 (by decide +kernel)
  have h361 := power 182376117 359944416 163 1 2 (by decide +kernel)
  have h362 := power 182376117 359944416 167 1 2 (by decide +kernel)
  have h363 := power 182376117 359944416 173 1 2 (by decide +kernel)
  have h364 := power 182376117 359944416 179 1 2 (by decide +kernel)
  have h365 := power 182376117 359944416 181 1 2 (by decide +kernel)
  have h366 := scan 182376117 359944416 183 3 (by decide +kernel)
  have h367 := split_prime (n := 182376117) (s := 359944416) (p := 181) (r := 2) (by decide) h366 (fun _ => h365)
  have h368 := split_prime (n := 182376117) (s := 359944416) (p := 179) (r := 2) (by decide) h367 (fun _ => h364)
  have h369 := split_prime (n := 182376117) (s := 359944416) (p := 177) (r := 2) (by decide) h368 (fun hp => False.elim ((by decide : ¬ Nat.Prime 177) hp))
  have h370 := split_prime (n := 182376117) (s := 359944416) (p := 175) (r := 2) (by decide) h369 (fun hp => False.elim ((by decide : ¬ Nat.Prime 175) hp))
  have h371 := split_prime (n := 182376117) (s := 359944416) (p := 173) (r := 2) (by decide) h370 (fun _ => h363)
  have h372 := split_prime (n := 182376117) (s := 359944416) (p := 171) (r := 2) (by decide) h371 (fun hp => False.elim ((by decide : ¬ Nat.Prime 171) hp))
  have h373 := split_prime (n := 182376117) (s := 359944416) (p := 169) (r := 2) (by decide) h372 (fun hp => False.elim ((by decide : ¬ Nat.Prime 169) hp))
  have h374 := split_prime (n := 182376117) (s := 359944416) (p := 167) (r := 2) (by decide) h373 (fun _ => h362)
  have h375 := split_prime (n := 182376117) (s := 359944416) (p := 165) (r := 2) (by decide) h374 (fun hp => False.elim ((by decide : ¬ Nat.Prime 165) hp))
  have h376 := split_prime (n := 182376117) (s := 359944416) (p := 163) (r := 2) (by decide) h375 (fun _ => h361)
  have h377 := split_prime (n := 182376117) (s := 359944416) (p := 161) (r := 2) (by decide) h376 (fun hp => False.elim ((by decide : ¬ Nat.Prime 161) hp))
  have h378 := split_prime (n := 182376117) (s := 359944416) (p := 159) (r := 2) (by decide) h377 (fun hp => False.elim ((by decide : ¬ Nat.Prime 159) hp))
  have h379 := split_prime (n := 182376117) (s := 359944416) (p := 157) (r := 2) (by decide) h378 (fun _ => h360)
  have h380 := split_prime (n := 182376117) (s := 359944416) (p := 155) (r := 2) (by decide) h379 (fun hp => False.elim ((by decide : ¬ Nat.Prime 155) hp))
  have h381 := split_prime (n := 182376117) (s := 359944416) (p := 153) (r := 2) (by decide) h380 (fun hp => False.elim ((by decide : ¬ Nat.Prime 153) hp))
  have h382 := split_prime (n := 182376117) (s := 359944416) (p := 151) (r := 2) (by decide) h381 (fun _ => h359)
  have h383 := split_prime (n := 182376117) (s := 359944416) (p := 149) (r := 2) (by decide) h382 (fun _ => h358)
  have h384 := split_prime (n := 182376117) (s := 359944416) (p := 147) (r := 2) (by decide) h383 (fun hp => False.elim ((by decide : ¬ Nat.Prime 147) hp))
  have h385 := split_prime (n := 182376117) (s := 359944416) (p := 145) (r := 2) (by decide) h384 (fun hp => False.elim ((by decide : ¬ Nat.Prime 145) hp))
  have h386 := split_prime (n := 182376117) (s := 359944416) (p := 143) (r := 2) (by decide) h385 (fun hp => False.elim ((by decide : ¬ Nat.Prime 143) hp))
  have h387 := split_prime (n := 182376117) (s := 359944416) (p := 141) (r := 2) (by decide) h386 (fun hp => False.elim ((by decide : ¬ Nat.Prime 141) hp))
  have h388 := split_prime (n := 182376117) (s := 359944416) (p := 139) (r := 2) (by decide) h387 (fun _ => h357)
  have h389 := split_prime (n := 182376117) (s := 359944416) (p := 137) (r := 2) (by decide) h388 (fun _ => h356)
  have h390 := split_prime (n := 182376117) (s := 359944416) (p := 135) (r := 2) (by decide) h389 (fun hp => False.elim ((by decide : ¬ Nat.Prime 135) hp))
  have h391 := split_prime (n := 182376117) (s := 359944416) (p := 133) (r := 2) (by decide) h390 (fun hp => False.elim ((by decide : ¬ Nat.Prime 133) hp))
  have h392 := split_prime (n := 182376117) (s := 359944416) (p := 131) (r := 2) (by decide) h391 (fun _ => h355)
  have h393 := split_prime (n := 182376117) (s := 359944416) (p := 129) (r := 2) (by decide) h392 (fun hp => False.elim ((by decide : ¬ Nat.Prime 129) hp))
  have h394 := split_prime (n := 182376117) (s := 359944416) (p := 127) (r := 2) (by decide) h393 (fun _ => h354)
  have h395 := split_prime (n := 182376117) (s := 359944416) (p := 125) (r := 2) (by decide) h394 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h396 := split_prime (n := 182376117) (s := 359944416) (p := 123) (r := 2) (by decide) h395 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h397 := split_prime (n := 182376117) (s := 359944416) (p := 121) (r := 2) (by decide) h396 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h398 := split_prime (n := 182376117) (s := 359944416) (p := 119) (r := 2) (by decide) h397 (fun hp => False.elim ((by decide : ¬ Nat.Prime 119) hp))
  have h399 := split_prime (n := 182376117) (s := 359944416) (p := 117) (r := 2) (by decide) h398 (fun hp => False.elim ((by decide : ¬ Nat.Prime 117) hp))
  have h400 := split_prime (n := 182376117) (s := 359944416) (p := 115) (r := 2) (by decide) h399 (fun hp => False.elim ((by decide : ¬ Nat.Prime 115) hp))
  have h401 := split_prime (n := 182376117) (s := 359944416) (p := 113) (r := 2) (by decide) h400 (fun _ => h353)
  have h402 := split_prime (n := 182376117) (s := 359944416) (p := 111) (r := 2) (by decide) h401 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h403 := split_prime (n := 182376117) (s := 359944416) (p := 109) (r := 2) (by decide) h402 (fun _ => h352)
  have h404 := split_prime (n := 182376117) (s := 359944416) (p := 107) (r := 2) (by decide) h403 (fun _ => h351)
  have h405 := split_prime (n := 182376117) (s := 359944416) (p := 105) (r := 2) (by decide) h404 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h406 := split_prime (n := 182376117) (s := 359944416) (p := 103) (r := 2) (by decide) h405 (fun _ => h350)
  have h407 := split_prime (n := 182376117) (s := 359944416) (p := 101) (r := 2) (by decide) h406 (fun _ => h349)
  have h408 := split_prime (n := 182376117) (s := 359944416) (p := 99) (r := 2) (by decide) h407 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h409 := split_prime (n := 182376117) (s := 359944416) (p := 97) (r := 2) (by decide) h408 (fun _ => h348)
  have h410 := split_prime (n := 182376117) (s := 359944416) (p := 95) (r := 2) (by decide) h409 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h411 := split_prime (n := 182376117) (s := 359944416) (p := 93) (r := 2) (by decide) h410 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h412 := split_prime (n := 182376117) (s := 359944416) (p := 91) (r := 2) (by decide) h411 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h413 := split_prime (n := 182376117) (s := 359944416) (p := 89) (r := 2) (by decide) h412 (fun _ => h347)
  have h414 := split_prime (n := 182376117) (s := 359944416) (p := 87) (r := 2) (by decide) h413 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h415 := split_prime (n := 182376117) (s := 359944416) (p := 85) (r := 2) (by decide) h414 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h416 := split_prime (n := 182376117) (s := 359944416) (p := 83) (r := 2) (by decide) h415 (fun _ => h346)
  have h417 := split_prime (n := 182376117) (s := 359944416) (p := 81) (r := 2) (by decide) h416 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h418 := split_prime (n := 182376117) (s := 359944416) (p := 79) (r := 2) (by decide) h417 (fun _ => h345)
  have h419 := split_prime (n := 182376117) (s := 359944416) (p := 77) (r := 2) (by decide) h418 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h420 := split_prime (n := 182376117) (s := 359944416) (p := 75) (r := 2) (by decide) h419 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h421 := split_jump (n := 182376117) (s := 359944416) (p := 21) (B := 73) (r := 2) (by decide) (by decide) h420
  have h422 := power 505197 944736 19 3 3 (by decide +kernel)
  have h423 := split_power (n := 505197) (s := 944736) (p := 19) (e := 2) (r := 3) h421 h422
  have h424 := split_power (n := 505197) (s := 944736) (p := 19) (e := 1) (r := 3) h344 h423
  have h425 := power 11619531 22673664 41 1 2 (by decide +kernel)
  have h426 := power 11619531 22673664 43 1 2 (by decide +kernel)
  have h427 := power 546117957 1088335872 281 1 1 (by decide +kernel)
  have h428 := power 546117957 1088335872 283 1 1 (by decide +kernel)
  have h429 := power 546117957 1088335872 293 1 1 (by decide +kernel)
  have h430 := power 546117957 1088335872 307 1 1 (by decide +kernel)
  have h431 := power 546117957 1088335872 311 1 1 (by decide +kernel)
  have h432 := power 546117957 1088335872 313 1 1 (by decide +kernel)
  have h433 := power 546117957 1088335872 317 1 1 (by decide +kernel)
  have h434 := power 546117957 1088335872 331 1 1 (by decide +kernel)
  have h435 := power 546117957 1088335872 337 1 1 (by decide +kernel)
  have h436 := power 546117957 1088335872 347 1 1 (by decide +kernel)
  have h437 := power 546117957 1088335872 349 1 1 (by decide +kernel)
  have h438 := power 546117957 1088335872 353 1 1 (by decide +kernel)
  have h439 := power 546117957 1088335872 359 1 1 (by decide +kernel)
  have h440 := power 546117957 1088335872 367 1 1 (by decide +kernel)
  have h441 := power 546117957 1088335872 373 1 1 (by decide +kernel)
  have h442 := power 546117957 1088335872 379 1 1 (by decide +kernel)
  have h443 := power 546117957 1088335872 383 1 1 (by decide +kernel)
  have h444 := power 546117957 1088335872 389 1 1 (by decide +kernel)
  have h445 := power 546117957 1088335872 397 1 1 (by decide +kernel)
  have h446 := power 546117957 1088335872 401 1 1 (by decide +kernel)
  have h447 := scan 546117957 1088335872 403 2 (by decide +kernel)
  have h448 := split_prime (n := 546117957) (s := 1088335872) (p := 401) (r := 1) (by decide) h447 (fun _ => h446)
  have h449 := split_prime (n := 546117957) (s := 1088335872) (p := 399) (r := 1) (by decide) h448 (fun hp => False.elim ((by decide : ¬ Nat.Prime 399) hp))
  have h450 := split_prime (n := 546117957) (s := 1088335872) (p := 397) (r := 1) (by decide) h449 (fun _ => h445)
  have h451 := split_prime (n := 546117957) (s := 1088335872) (p := 395) (r := 1) (by decide) h450 (fun hp => False.elim ((by decide : ¬ Nat.Prime 395) hp))
  have h452 := split_prime (n := 546117957) (s := 1088335872) (p := 393) (r := 1) (by decide) h451 (fun hp => False.elim ((by decide : ¬ Nat.Prime 393) hp))
  have h453 := split_prime (n := 546117957) (s := 1088335872) (p := 391) (r := 1) (by decide) h452 (fun hp => False.elim ((by decide : ¬ Nat.Prime 391) hp))
  have h454 := split_prime (n := 546117957) (s := 1088335872) (p := 389) (r := 1) (by decide) h453 (fun _ => h444)
  have h455 := split_prime (n := 546117957) (s := 1088335872) (p := 387) (r := 1) (by decide) h454 (fun hp => False.elim ((by decide : ¬ Nat.Prime 387) hp))
  have h456 := split_prime (n := 546117957) (s := 1088335872) (p := 385) (r := 1) (by decide) h455 (fun hp => False.elim ((by decide : ¬ Nat.Prime 385) hp))
  have h457 := split_prime (n := 546117957) (s := 1088335872) (p := 383) (r := 1) (by decide) h456 (fun _ => h443)
  have h458 := split_prime (n := 546117957) (s := 1088335872) (p := 381) (r := 1) (by decide) h457 (fun hp => False.elim ((by decide : ¬ Nat.Prime 381) hp))
  have h459 := split_prime (n := 546117957) (s := 1088335872) (p := 379) (r := 1) (by decide) h458 (fun _ => h442)
  have h460 := split_prime (n := 546117957) (s := 1088335872) (p := 377) (r := 1) (by decide) h459 (fun hp => False.elim ((by decide : ¬ Nat.Prime 377) hp))
  have h461 := split_prime (n := 546117957) (s := 1088335872) (p := 375) (r := 1) (by decide) h460 (fun hp => False.elim ((by decide : ¬ Nat.Prime 375) hp))
  have h462 := split_prime (n := 546117957) (s := 1088335872) (p := 373) (r := 1) (by decide) h461 (fun _ => h441)
  have h463 := split_prime (n := 546117957) (s := 1088335872) (p := 371) (r := 1) (by decide) h462 (fun hp => False.elim ((by decide : ¬ Nat.Prime 371) hp))
  have h464 := split_prime (n := 546117957) (s := 1088335872) (p := 369) (r := 1) (by decide) h463 (fun hp => False.elim ((by decide : ¬ Nat.Prime 369) hp))
  have h465 := split_prime (n := 546117957) (s := 1088335872) (p := 367) (r := 1) (by decide) h464 (fun _ => h440)
  have h466 := split_prime (n := 546117957) (s := 1088335872) (p := 365) (r := 1) (by decide) h465 (fun hp => False.elim ((by decide : ¬ Nat.Prime 365) hp))
  have h467 := split_prime (n := 546117957) (s := 1088335872) (p := 363) (r := 1) (by decide) h466 (fun hp => False.elim ((by decide : ¬ Nat.Prime 363) hp))
  have h468 := split_prime (n := 546117957) (s := 1088335872) (p := 361) (r := 1) (by decide) h467 (fun hp => False.elim ((by decide : ¬ Nat.Prime 361) hp))
  have h469 := split_prime (n := 546117957) (s := 1088335872) (p := 359) (r := 1) (by decide) h468 (fun _ => h439)
  have h470 := split_prime (n := 546117957) (s := 1088335872) (p := 357) (r := 1) (by decide) h469 (fun hp => False.elim ((by decide : ¬ Nat.Prime 357) hp))
  have h471 := split_prime (n := 546117957) (s := 1088335872) (p := 355) (r := 1) (by decide) h470 (fun hp => False.elim ((by decide : ¬ Nat.Prime 355) hp))
  have h472 := split_prime (n := 546117957) (s := 1088335872) (p := 353) (r := 1) (by decide) h471 (fun _ => h438)
  have h473 := split_prime (n := 546117957) (s := 1088335872) (p := 351) (r := 1) (by decide) h472 (fun hp => False.elim ((by decide : ¬ Nat.Prime 351) hp))
  have h474 := split_prime (n := 546117957) (s := 1088335872) (p := 349) (r := 1) (by decide) h473 (fun _ => h437)
  have h475 := split_prime (n := 546117957) (s := 1088335872) (p := 347) (r := 1) (by decide) h474 (fun _ => h436)
  have h476 := split_prime (n := 546117957) (s := 1088335872) (p := 345) (r := 1) (by decide) h475 (fun hp => False.elim ((by decide : ¬ Nat.Prime 345) hp))
  have h477 := split_prime (n := 546117957) (s := 1088335872) (p := 343) (r := 1) (by decide) h476 (fun hp => False.elim ((by decide : ¬ Nat.Prime 343) hp))
  have h478 := split_prime (n := 546117957) (s := 1088335872) (p := 341) (r := 1) (by decide) h477 (fun hp => False.elim ((by decide : ¬ Nat.Prime 341) hp))
  have h479 := split_prime (n := 546117957) (s := 1088335872) (p := 339) (r := 1) (by decide) h478 (fun hp => False.elim ((by decide : ¬ Nat.Prime 339) hp))
  have h480 := split_prime (n := 546117957) (s := 1088335872) (p := 337) (r := 1) (by decide) h479 (fun _ => h435)
  have h481 := split_prime (n := 546117957) (s := 1088335872) (p := 335) (r := 1) (by decide) h480 (fun hp => False.elim ((by decide : ¬ Nat.Prime 335) hp))
  have h482 := split_prime (n := 546117957) (s := 1088335872) (p := 333) (r := 1) (by decide) h481 (fun hp => False.elim ((by decide : ¬ Nat.Prime 333) hp))
  have h483 := split_prime (n := 546117957) (s := 1088335872) (p := 331) (r := 1) (by decide) h482 (fun _ => h434)
  have h484 := split_prime (n := 546117957) (s := 1088335872) (p := 329) (r := 1) (by decide) h483 (fun hp => False.elim ((by decide : ¬ Nat.Prime 329) hp))
  have h485 := split_prime (n := 546117957) (s := 1088335872) (p := 327) (r := 1) (by decide) h484 (fun hp => False.elim ((by decide : ¬ Nat.Prime 327) hp))
  have h486 := split_prime (n := 546117957) (s := 1088335872) (p := 325) (r := 1) (by decide) h485 (fun hp => False.elim ((by decide : ¬ Nat.Prime 325) hp))
  have h487 := split_prime (n := 546117957) (s := 1088335872) (p := 323) (r := 1) (by decide) h486 (fun hp => False.elim ((by decide : ¬ Nat.Prime 323) hp))
  have h488 := split_prime (n := 546117957) (s := 1088335872) (p := 321) (r := 1) (by decide) h487 (fun hp => False.elim ((by decide : ¬ Nat.Prime 321) hp))
  have h489 := split_prime (n := 546117957) (s := 1088335872) (p := 319) (r := 1) (by decide) h488 (fun hp => False.elim ((by decide : ¬ Nat.Prime 319) hp))
  have h490 := split_prime (n := 546117957) (s := 1088335872) (p := 317) (r := 1) (by decide) h489 (fun _ => h433)
  have h491 := split_prime (n := 546117957) (s := 1088335872) (p := 315) (r := 1) (by decide) h490 (fun hp => False.elim ((by decide : ¬ Nat.Prime 315) hp))
  have h492 := split_prime (n := 546117957) (s := 1088335872) (p := 313) (r := 1) (by decide) h491 (fun _ => h432)
  have h493 := split_prime (n := 546117957) (s := 1088335872) (p := 311) (r := 1) (by decide) h492 (fun _ => h431)
  have h494 := split_prime (n := 546117957) (s := 1088335872) (p := 309) (r := 1) (by decide) h493 (fun hp => False.elim ((by decide : ¬ Nat.Prime 309) hp))
  have h495 := split_prime (n := 546117957) (s := 1088335872) (p := 307) (r := 1) (by decide) h494 (fun _ => h430)
  have h496 := split_prime (n := 546117957) (s := 1088335872) (p := 305) (r := 1) (by decide) h495 (fun hp => False.elim ((by decide : ¬ Nat.Prime 305) hp))
  have h497 := split_prime (n := 546117957) (s := 1088335872) (p := 303) (r := 1) (by decide) h496 (fun hp => False.elim ((by decide : ¬ Nat.Prime 303) hp))
  have h498 := split_prime (n := 546117957) (s := 1088335872) (p := 301) (r := 1) (by decide) h497 (fun hp => False.elim ((by decide : ¬ Nat.Prime 301) hp))
  have h499 := split_prime (n := 546117957) (s := 1088335872) (p := 299) (r := 1) (by decide) h498 (fun hp => False.elim ((by decide : ¬ Nat.Prime 299) hp))
  have h500 := split_prime (n := 546117957) (s := 1088335872) (p := 297) (r := 1) (by decide) h499 (fun hp => False.elim ((by decide : ¬ Nat.Prime 297) hp))
  have h501 := split_prime (n := 546117957) (s := 1088335872) (p := 295) (r := 1) (by decide) h500 (fun hp => False.elim ((by decide : ¬ Nat.Prime 295) hp))
  have h502 := split_prime (n := 546117957) (s := 1088335872) (p := 293) (r := 1) (by decide) h501 (fun _ => h429)
  have h503 := split_prime (n := 546117957) (s := 1088335872) (p := 291) (r := 1) (by decide) h502 (fun hp => False.elim ((by decide : ¬ Nat.Prime 291) hp))
  have h504 := split_prime (n := 546117957) (s := 1088335872) (p := 289) (r := 1) (by decide) h503 (fun hp => False.elim ((by decide : ¬ Nat.Prime 289) hp))
  have h505 := split_prime (n := 546117957) (s := 1088335872) (p := 287) (r := 1) (by decide) h504 (fun hp => False.elim ((by decide : ¬ Nat.Prime 287) hp))
  have h506 := split_prime (n := 546117957) (s := 1088335872) (p := 285) (r := 1) (by decide) h505 (fun hp => False.elim ((by decide : ¬ Nat.Prime 285) hp))
  have h507 := split_prime (n := 546117957) (s := 1088335872) (p := 283) (r := 1) (by decide) h506 (fun _ => h428)
  have h508 := split_prime (n := 546117957) (s := 1088335872) (p := 281) (r := 1) (by decide) h507 (fun _ => h427)
  have h509 := split_jump (n := 546117957) (s := 1088335872) (p := 49) (B := 279) (r := 1) (by decide) (by decide) h508
  have h510 := power 11619531 22673664 47 2 2 (by decide +kernel)
  have h511 := split_power (n := 11619531) (s := 22673664) (p := 47) (e := 1) (r := 2) h509 h510
  have h512 := power 11619531 22673664 53 1 2 (by decide +kernel)
  have h513 := power 11619531 22673664 59 1 2 (by decide +kernel)
  have h514 := power 11619531 22673664 61 1 2 (by decide +kernel)
  have h515 := power 11619531 22673664 67 1 2 (by decide +kernel)
  have h516 := power 11619531 22673664 71 1 2 (by decide +kernel)
  have h517 := power 11619531 22673664 73 1 2 (by decide +kernel)
  have h518 := power 11619531 22673664 79 1 2 (by decide +kernel)
  have h519 := power 11619531 22673664 83 1 2 (by decide +kernel)
  have h520 := power 11619531 22673664 89 1 2 (by decide +kernel)
  have h521 := scan 11619531 22673664 91 3 (by decide +kernel)
  have h522 := split_prime (n := 11619531) (s := 22673664) (p := 89) (r := 2) (by decide) h521 (fun _ => h520)
  have h523 := split_prime (n := 11619531) (s := 22673664) (p := 87) (r := 2) (by decide) h522 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h524 := split_prime (n := 11619531) (s := 22673664) (p := 85) (r := 2) (by decide) h523 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h525 := split_prime (n := 11619531) (s := 22673664) (p := 83) (r := 2) (by decide) h524 (fun _ => h519)
  have h526 := split_prime (n := 11619531) (s := 22673664) (p := 81) (r := 2) (by decide) h525 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h527 := split_prime (n := 11619531) (s := 22673664) (p := 79) (r := 2) (by decide) h526 (fun _ => h518)
  have h528 := split_prime (n := 11619531) (s := 22673664) (p := 77) (r := 2) (by decide) h527 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h529 := split_prime (n := 11619531) (s := 22673664) (p := 75) (r := 2) (by decide) h528 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h530 := split_prime (n := 11619531) (s := 22673664) (p := 73) (r := 2) (by decide) h529 (fun _ => h517)
  have h531 := split_prime (n := 11619531) (s := 22673664) (p := 71) (r := 2) (by decide) h530 (fun _ => h516)
  have h532 := split_prime (n := 11619531) (s := 22673664) (p := 69) (r := 2) (by decide) h531 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h533 := split_prime (n := 11619531) (s := 22673664) (p := 67) (r := 2) (by decide) h532 (fun _ => h515)
  have h534 := split_prime (n := 11619531) (s := 22673664) (p := 65) (r := 2) (by decide) h533 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h535 := split_prime (n := 11619531) (s := 22673664) (p := 63) (r := 2) (by decide) h534 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h536 := split_prime (n := 11619531) (s := 22673664) (p := 61) (r := 2) (by decide) h535 (fun _ => h514)
  have h537 := split_prime (n := 11619531) (s := 22673664) (p := 59) (r := 2) (by decide) h536 (fun _ => h513)
  have h538 := split_prime (n := 11619531) (s := 22673664) (p := 57) (r := 2) (by decide) h537 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h539 := split_prime (n := 11619531) (s := 22673664) (p := 55) (r := 2) (by decide) h538 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h540 := split_prime (n := 11619531) (s := 22673664) (p := 53) (r := 2) (by decide) h539 (fun _ => h512)
  have h541 := split_prime (n := 11619531) (s := 22673664) (p := 51) (r := 2) (by decide) h540 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h542 := split_prime (n := 11619531) (s := 22673664) (p := 49) (r := 2) (by decide) h541 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h543 := split_prime (n := 11619531) (s := 22673664) (p := 47) (r := 2) (by decide) h542 (fun _ => h511)
  have h544 := split_prime (n := 11619531) (s := 22673664) (p := 45) (r := 2) (by decide) h543 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h545 := split_prime (n := 11619531) (s := 22673664) (p := 43) (r := 2) (by decide) h544 (fun _ => h426)
  have h546 := split_prime (n := 11619531) (s := 22673664) (p := 41) (r := 2) (by decide) h545 (fun _ => h425)
  have h547 := split_jump (n := 11619531) (s := 22673664) (p := 25) (B := 39) (r := 2) (by decide) (by decide) h546
  have h548 := power 267249213 522439008 47 1 2 (by decide +kernel)
  have h549 := power 267249213 522439008 53 1 2 (by decide +kernel)
  have h550 := power 267249213 522439008 59 1 2 (by decide +kernel)
  have h551 := power 267249213 522439008 61 1 2 (by decide +kernel)
  have h552 := power 267249213 522439008 67 1 2 (by decide +kernel)
  have h553 := scan 267249213 522439008 69 3 (by decide +kernel)
  have h554 := split_prime (n := 267249213) (s := 522439008) (p := 67) (r := 2) (by decide) h553 (fun _ => h552)
  have h555 := split_prime (n := 267249213) (s := 522439008) (p := 65) (r := 2) (by decide) h554 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h556 := split_prime (n := 267249213) (s := 522439008) (p := 63) (r := 2) (by decide) h555 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h557 := split_prime (n := 267249213) (s := 522439008) (p := 61) (r := 2) (by decide) h556 (fun _ => h551)
  have h558 := split_prime (n := 267249213) (s := 522439008) (p := 59) (r := 2) (by decide) h557 (fun _ => h550)
  have h559 := split_prime (n := 267249213) (s := 522439008) (p := 57) (r := 2) (by decide) h558 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h560 := split_prime (n := 267249213) (s := 522439008) (p := 55) (r := 2) (by decide) h559 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h561 := split_prime (n := 267249213) (s := 522439008) (p := 53) (r := 2) (by decide) h560 (fun _ => h549)
  have h562 := split_prime (n := 267249213) (s := 522439008) (p := 51) (r := 2) (by decide) h561 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h563 := split_prime (n := 267249213) (s := 522439008) (p := 49) (r := 2) (by decide) h562 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h564 := split_prime (n := 267249213) (s := 522439008) (p := 47) (r := 2) (by decide) h563 (fun _ => h548)
  have h565 := split_prime (n := 267249213) (s := 522439008) (p := 45) (r := 2) (by decide) h564 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h566 := split_jump (n := 267249213) (s := 522439008) (p := 25) (B := 43) (r := 2) (by decide) (by decide) h565
  have h567 := power 505197 944736 23 3 3 (by decide +kernel)
  have h568 := split_power (n := 505197) (s := 944736) (p := 23) (e := 2) (r := 3) h566 h567
  have h569 := split_power (n := 505197) (s := 944736) (p := 23) (e := 1) (r := 3) h547 h568
  have h570 := power 14650713 28342080 31 1 2 (by decide +kernel)
  have h571 := power 14650713 28342080 37 1 2 (by decide +kernel)
  have h572 := power 14650713 28342080 41 1 2 (by decide +kernel)
  have h573 := power 14650713 28342080 43 1 2 (by decide +kernel)
  have h574 := power 14650713 28342080 47 1 2 (by decide +kernel)
  have h575 := power 14650713 28342080 53 1 2 (by decide +kernel)
  have h576 := power 14650713 28342080 59 1 2 (by decide +kernel)
  have h577 := power 14650713 28342080 61 1 2 (by decide +kernel)
  have h578 := scan 14650713 28342080 63 3 (by decide +kernel)
  have h579 := split_prime (n := 14650713) (s := 28342080) (p := 61) (r := 2) (by decide) h578 (fun _ => h577)
  have h580 := split_prime (n := 14650713) (s := 28342080) (p := 59) (r := 2) (by decide) h579 (fun _ => h576)
  have h581 := split_prime (n := 14650713) (s := 28342080) (p := 57) (r := 2) (by decide) h580 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h582 := split_prime (n := 14650713) (s := 28342080) (p := 55) (r := 2) (by decide) h581 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h583 := split_prime (n := 14650713) (s := 28342080) (p := 53) (r := 2) (by decide) h582 (fun _ => h575)
  have h584 := split_prime (n := 14650713) (s := 28342080) (p := 51) (r := 2) (by decide) h583 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h585 := split_prime (n := 14650713) (s := 28342080) (p := 49) (r := 2) (by decide) h584 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h586 := split_prime (n := 14650713) (s := 28342080) (p := 47) (r := 2) (by decide) h585 (fun _ => h574)
  have h587 := split_prime (n := 14650713) (s := 28342080) (p := 45) (r := 2) (by decide) h586 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h588 := split_prime (n := 14650713) (s := 28342080) (p := 43) (r := 2) (by decide) h587 (fun _ => h573)
  have h589 := split_prime (n := 14650713) (s := 28342080) (p := 41) (r := 2) (by decide) h588 (fun _ => h572)
  have h590 := split_prime (n := 14650713) (s := 28342080) (p := 39) (r := 2) (by decide) h589 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h591 := split_prime (n := 14650713) (s := 28342080) (p := 37) (r := 2) (by decide) h590 (fun _ => h571)
  have h592 := split_prime (n := 14650713) (s := 28342080) (p := 35) (r := 2) (by decide) h591 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h593 := split_prime (n := 14650713) (s := 28342080) (p := 33) (r := 2) (by decide) h592 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h594 := split_prime (n := 14650713) (s := 28342080) (p := 31) (r := 2) (by decide) h593 (fun _ => h570)
  have h595 := power 424870677 822865056 31 1 2 (by decide +kernel)
  have h596 := power 424870677 822865056 37 1 2 (by decide +kernel)
  have h597 := power 424870677 822865056 41 1 2 (by decide +kernel)
  have h598 := power 424870677 822865056 43 1 2 (by decide +kernel)
  have h599 := power 424870677 822865056 47 1 2 (by decide +kernel)
  have h600 := scan 424870677 822865056 49 3 (by decide +kernel)
  have h601 := split_prime (n := 424870677) (s := 822865056) (p := 47) (r := 2) (by decide) h600 (fun _ => h599)
  have h602 := split_prime (n := 424870677) (s := 822865056) (p := 45) (r := 2) (by decide) h601 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h603 := split_prime (n := 424870677) (s := 822865056) (p := 43) (r := 2) (by decide) h602 (fun _ => h598)
  have h604 := split_prime (n := 424870677) (s := 822865056) (p := 41) (r := 2) (by decide) h603 (fun _ => h597)
  have h605 := split_prime (n := 424870677) (s := 822865056) (p := 39) (r := 2) (by decide) h604 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h606 := split_prime (n := 424870677) (s := 822865056) (p := 37) (r := 2) (by decide) h605 (fun _ => h596)
  have h607 := split_prime (n := 424870677) (s := 822865056) (p := 35) (r := 2) (by decide) h606 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h608 := split_prime (n := 424870677) (s := 822865056) (p := 33) (r := 2) (by decide) h607 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h609 := split_prime (n := 424870677) (s := 822865056) (p := 31) (r := 2) (by decide) h608 (fun _ => h595)
  have h610 := power 505197 944736 29 3 3 (by decide +kernel)
  have h611 := split_power (n := 505197) (s := 944736) (p := 29) (e := 2) (r := 3) h609 h610
  have h612 := split_power (n := 505197) (s := 944736) (p := 29) (e := 1) (r := 3) h594 h611
  have h613 := power 15661107 30231552 37 1 2 (by decide +kernel)
  have h614 := power 15661107 30231552 41 1 2 (by decide +kernel)
  have h615 := power 15661107 30231552 43 1 2 (by decide +kernel)
  have h616 := power 15661107 30231552 47 1 2 (by decide +kernel)
  have h617 := power 15661107 30231552 53 1 2 (by decide +kernel)
  have h618 := power 15661107 30231552 59 1 2 (by decide +kernel)
  have h619 := scan 15661107 30231552 61 3 (by decide +kernel)
  have h620 := split_prime (n := 15661107) (s := 30231552) (p := 59) (r := 2) (by decide) h619 (fun _ => h618)
  have h621 := split_prime (n := 15661107) (s := 30231552) (p := 57) (r := 2) (by decide) h620 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h622 := split_prime (n := 15661107) (s := 30231552) (p := 55) (r := 2) (by decide) h621 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h623 := split_prime (n := 15661107) (s := 30231552) (p := 53) (r := 2) (by decide) h622 (fun _ => h617)
  have h624 := split_prime (n := 15661107) (s := 30231552) (p := 51) (r := 2) (by decide) h623 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h625 := split_prime (n := 15661107) (s := 30231552) (p := 49) (r := 2) (by decide) h624 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h626 := split_prime (n := 15661107) (s := 30231552) (p := 47) (r := 2) (by decide) h625 (fun _ => h616)
  have h627 := split_prime (n := 15661107) (s := 30231552) (p := 45) (r := 2) (by decide) h626 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h628 := split_prime (n := 15661107) (s := 30231552) (p := 43) (r := 2) (by decide) h627 (fun _ => h615)
  have h629 := split_prime (n := 15661107) (s := 30231552) (p := 41) (r := 2) (by decide) h628 (fun _ => h614)
  have h630 := split_prime (n := 15661107) (s := 30231552) (p := 39) (r := 2) (by decide) h629 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h631 := split_prime (n := 15661107) (s := 30231552) (p := 37) (r := 2) (by decide) h630 (fun _ => h613)
  have h632 := split_prime (n := 15661107) (s := 30231552) (p := 35) (r := 2) (by decide) h631 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h633 := split_prime (n := 15661107) (s := 30231552) (p := 33) (r := 2) (by decide) h632 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h634 := power 485494317 938122848 37 1 2 (by decide +kernel)
  have h635 := scan 485494317 938122848 39 3 (by decide +kernel)
  have h636 := split_prime (n := 485494317) (s := 938122848) (p := 37) (r := 2) (by decide) h635 (fun _ => h634)
  have h637 := split_prime (n := 485494317) (s := 938122848) (p := 35) (r := 2) (by decide) h636 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h638 := split_prime (n := 485494317) (s := 938122848) (p := 33) (r := 2) (by decide) h637 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h639 := power 505197 944736 31 3 3 (by decide +kernel)
  have h640 := split_power (n := 505197) (s := 944736) (p := 31) (e := 2) (r := 3) h638 h639
  have h641 := split_power (n := 505197) (s := 944736) (p := 31) (e := 1) (r := 3) h633 h640
  have h642 := power 18692289 35899968 41 1 2 (by decide +kernel)
  have h643 := power 18692289 35899968 43 1 2 (by decide +kernel)
  have h644 := power 18692289 35899968 47 1 2 (by decide +kernel)
  have h645 := scan 18692289 35899968 49 3 (by decide +kernel)
  have h646 := split_prime (n := 18692289) (s := 35899968) (p := 47) (r := 2) (by decide) h645 (fun _ => h644)
  have h647 := split_prime (n := 18692289) (s := 35899968) (p := 45) (r := 2) (by decide) h646 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h648 := split_prime (n := 18692289) (s := 35899968) (p := 43) (r := 2) (by decide) h647 (fun _ => h643)
  have h649 := split_prime (n := 18692289) (s := 35899968) (p := 41) (r := 2) (by decide) h648 (fun _ => h642)
  have h650 := split_prime (n := 18692289) (s := 35899968) (p := 39) (r := 2) (by decide) h649 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h651 := power 505197 944736 37 2 3 (by decide +kernel)
  have h652 := split_power (n := 505197) (s := 944736) (p := 37) (e := 1) (r := 3) h650 h651
  have h653 := power 505197 944736 41 1 3 (by decide +kernel)
  have h654 := power 505197 944736 43 1 3 (by decide +kernel)
  have h655 := scan 505197 944736 45 4 (by decide +kernel)
  have h656 := split_prime (n := 505197) (s := 944736) (p := 43) (r := 3) (by decide) h655 (fun _ => h654)
  have h657 := split_prime (n := 505197) (s := 944736) (p := 41) (r := 3) (by decide) h656 (fun _ => h653)
  have h658 := split_prime (n := 505197) (s := 944736) (p := 39) (r := 3) (by decide) h657 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h659 := split_prime (n := 505197) (s := 944736) (p := 37) (r := 3) (by decide) h658 (fun _ => h652)
  have h660 := split_prime (n := 505197) (s := 944736) (p := 35) (r := 3) (by decide) h659 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h661 := split_prime (n := 505197) (s := 944736) (p := 33) (r := 3) (by decide) h660 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h662 := split_prime (n := 505197) (s := 944736) (p := 31) (r := 3) (by decide) h661 (fun _ => h641)
  have h663 := split_prime (n := 505197) (s := 944736) (p := 29) (r := 3) (by decide) h662 (fun _ => h612)
  have h664 := split_prime (n := 505197) (s := 944736) (p := 27) (r := 3) (by decide) h663 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h665 := split_prime (n := 505197) (s := 944736) (p := 25) (r := 3) (by decide) h664 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h666 := split_prime (n := 505197) (s := 944736) (p := 23) (r := 3) (by decide) h665 (fun _ => h569)
  have h667 := split_prime (n := 505197) (s := 944736) (p := 21) (r := 3) (by decide) h666 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h668 := split_prime (n := 505197) (s := 944736) (p := 19) (r := 3) (by decide) h667 (fun _ => h424)
  have h669 := split_prime (n := 505197) (s := 944736) (p := 17) (r := 3) (by decide) h668 (fun _ => h113)
  have h670 := split_prime (n := 505197) (s := 944736) (p := 15) (r := 3) (by decide) h669 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h671 := split_jump (n := 505197) (s := 944736) (p := 13) (B := 13) (r := 3) (by decide) (by decide) h670
  have h672 := power 5557167 10470824 17 1 3 (by decide +kernel)
  have h673 := power 5557167 10470824 19 1 3 (by decide +kernel)
  have h674 := power 127814841 251299776 59 1 2 (by decide +kernel)
  have h675 := power 127814841 251299776 61 1 2 (by decide +kernel)
  have h676 := power 127814841 251299776 67 1 2 (by decide +kernel)
  have h677 := power 127814841 251299776 71 1 2 (by decide +kernel)
  have h678 := power 127814841 251299776 73 1 2 (by decide +kernel)
  have h679 := power 127814841 251299776 79 1 2 (by decide +kernel)
  have h680 := power 127814841 251299776 83 1 2 (by decide +kernel)
  have h681 := power 127814841 251299776 89 1 2 (by decide +kernel)
  have h682 := power 127814841 251299776 97 1 2 (by decide +kernel)
  have h683 := power 127814841 251299776 101 1 2 (by decide +kernel)
  have h684 := power 127814841 251299776 103 1 2 (by decide +kernel)
  have h685 := power 127814841 251299776 107 1 2 (by decide +kernel)
  have h686 := power 127814841 251299776 109 1 2 (by decide +kernel)
  have h687 := power 127814841 251299776 113 1 2 (by decide +kernel)
  have h688 := power 127814841 251299776 127 1 2 (by decide +kernel)
  have h689 := scan 127814841 251299776 129 3 (by decide +kernel)
  have h690 := split_prime (n := 127814841) (s := 251299776) (p := 127) (r := 2) (by decide) h689 (fun _ => h688)
  have h691 := split_prime (n := 127814841) (s := 251299776) (p := 125) (r := 2) (by decide) h690 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h692 := split_prime (n := 127814841) (s := 251299776) (p := 123) (r := 2) (by decide) h691 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h693 := split_prime (n := 127814841) (s := 251299776) (p := 121) (r := 2) (by decide) h692 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h694 := split_prime (n := 127814841) (s := 251299776) (p := 119) (r := 2) (by decide) h693 (fun hp => False.elim ((by decide : ¬ Nat.Prime 119) hp))
  have h695 := split_prime (n := 127814841) (s := 251299776) (p := 117) (r := 2) (by decide) h694 (fun hp => False.elim ((by decide : ¬ Nat.Prime 117) hp))
  have h696 := split_prime (n := 127814841) (s := 251299776) (p := 115) (r := 2) (by decide) h695 (fun hp => False.elim ((by decide : ¬ Nat.Prime 115) hp))
  have h697 := split_prime (n := 127814841) (s := 251299776) (p := 113) (r := 2) (by decide) h696 (fun _ => h687)
  have h698 := split_prime (n := 127814841) (s := 251299776) (p := 111) (r := 2) (by decide) h697 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h699 := split_prime (n := 127814841) (s := 251299776) (p := 109) (r := 2) (by decide) h698 (fun _ => h686)
  have h700 := split_prime (n := 127814841) (s := 251299776) (p := 107) (r := 2) (by decide) h699 (fun _ => h685)
  have h701 := split_prime (n := 127814841) (s := 251299776) (p := 105) (r := 2) (by decide) h700 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h702 := split_prime (n := 127814841) (s := 251299776) (p := 103) (r := 2) (by decide) h701 (fun _ => h684)
  have h703 := split_prime (n := 127814841) (s := 251299776) (p := 101) (r := 2) (by decide) h702 (fun _ => h683)
  have h704 := split_prime (n := 127814841) (s := 251299776) (p := 99) (r := 2) (by decide) h703 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h705 := split_prime (n := 127814841) (s := 251299776) (p := 97) (r := 2) (by decide) h704 (fun _ => h682)
  have h706 := split_prime (n := 127814841) (s := 251299776) (p := 95) (r := 2) (by decide) h705 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h707 := split_prime (n := 127814841) (s := 251299776) (p := 93) (r := 2) (by decide) h706 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h708 := split_prime (n := 127814841) (s := 251299776) (p := 91) (r := 2) (by decide) h707 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h709 := split_prime (n := 127814841) (s := 251299776) (p := 89) (r := 2) (by decide) h708 (fun _ => h681)
  have h710 := split_prime (n := 127814841) (s := 251299776) (p := 87) (r := 2) (by decide) h709 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h711 := split_prime (n := 127814841) (s := 251299776) (p := 85) (r := 2) (by decide) h710 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h712 := split_prime (n := 127814841) (s := 251299776) (p := 83) (r := 2) (by decide) h711 (fun _ => h680)
  have h713 := split_prime (n := 127814841) (s := 251299776) (p := 81) (r := 2) (by decide) h712 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h714 := split_prime (n := 127814841) (s := 251299776) (p := 79) (r := 2) (by decide) h713 (fun _ => h679)
  have h715 := split_prime (n := 127814841) (s := 251299776) (p := 77) (r := 2) (by decide) h714 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h716 := split_prime (n := 127814841) (s := 251299776) (p := 75) (r := 2) (by decide) h715 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h717 := split_prime (n := 127814841) (s := 251299776) (p := 73) (r := 2) (by decide) h716 (fun _ => h678)
  have h718 := split_prime (n := 127814841) (s := 251299776) (p := 71) (r := 2) (by decide) h717 (fun _ => h677)
  have h719 := split_prime (n := 127814841) (s := 251299776) (p := 69) (r := 2) (by decide) h718 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h720 := split_prime (n := 127814841) (s := 251299776) (p := 67) (r := 2) (by decide) h719 (fun _ => h676)
  have h721 := split_prime (n := 127814841) (s := 251299776) (p := 65) (r := 2) (by decide) h720 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h722 := split_prime (n := 127814841) (s := 251299776) (p := 63) (r := 2) (by decide) h721 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h723 := split_prime (n := 127814841) (s := 251299776) (p := 61) (r := 2) (by decide) h722 (fun _ => h675)
  have h724 := split_prime (n := 127814841) (s := 251299776) (p := 59) (r := 2) (by decide) h723 (fun _ => h674)
  have h725 := split_jump (n := 127814841) (s := 251299776) (p := 25) (B := 57) (r := 2) (by decide) (by decide) h724
  have h726 := power 5557167 10470824 23 2 3 (by decide +kernel)
  have h727 := split_power (n := 5557167) (s := 10470824) (p := 23) (e := 1) (r := 3) h725 h726
  have h728 := power 161157843 314124720 41 1 2 (by decide +kernel)
  have h729 := power 161157843 314124720 43 1 2 (by decide +kernel)
  have h730 := power 161157843 314124720 47 1 2 (by decide +kernel)
  have h731 := power 161157843 314124720 53 1 2 (by decide +kernel)
  have h732 := power 161157843 314124720 59 1 2 (by decide +kernel)
  have h733 := power 161157843 314124720 61 1 2 (by decide +kernel)
  have h734 := power 161157843 314124720 67 1 2 (by decide +kernel)
  have h735 := scan 161157843 314124720 69 3 (by decide +kernel)
  have h736 := split_prime (n := 161157843) (s := 314124720) (p := 67) (r := 2) (by decide) h735 (fun _ => h734)
  have h737 := split_prime (n := 161157843) (s := 314124720) (p := 65) (r := 2) (by decide) h736 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h738 := split_prime (n := 161157843) (s := 314124720) (p := 63) (r := 2) (by decide) h737 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h739 := split_prime (n := 161157843) (s := 314124720) (p := 61) (r := 2) (by decide) h738 (fun _ => h733)
  have h740 := split_prime (n := 161157843) (s := 314124720) (p := 59) (r := 2) (by decide) h739 (fun _ => h732)
  have h741 := split_prime (n := 161157843) (s := 314124720) (p := 57) (r := 2) (by decide) h740 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h742 := split_prime (n := 161157843) (s := 314124720) (p := 55) (r := 2) (by decide) h741 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h743 := split_prime (n := 161157843) (s := 314124720) (p := 53) (r := 2) (by decide) h742 (fun _ => h731)
  have h744 := split_prime (n := 161157843) (s := 314124720) (p := 51) (r := 2) (by decide) h743 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h745 := split_prime (n := 161157843) (s := 314124720) (p := 49) (r := 2) (by decide) h744 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h746 := split_prime (n := 161157843) (s := 314124720) (p := 47) (r := 2) (by decide) h745 (fun _ => h730)
  have h747 := split_prime (n := 161157843) (s := 314124720) (p := 45) (r := 2) (by decide) h746 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h748 := split_prime (n := 161157843) (s := 314124720) (p := 43) (r := 2) (by decide) h747 (fun _ => h729)
  have h749 := split_prime (n := 161157843) (s := 314124720) (p := 41) (r := 2) (by decide) h748 (fun _ => h728)
  have h750 := split_prime (n := 161157843) (s := 314124720) (p := 39) (r := 2) (by decide) h749 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h751 := split_jump (n := 161157843) (s := 314124720) (p := 31) (B := 37) (r := 2) (by decide) (by decide) h750
  have h752 := power 5557167 10470824 29 2 3 (by decide +kernel)
  have h753 := split_power (n := 5557167) (s := 10470824) (p := 29) (e := 1) (r := 3) h751 h752
  have h754 := power 172272177 335066368 37 1 2 (by decide +kernel)
  have h755 := power 172272177 335066368 41 1 2 (by decide +kernel)
  have h756 := power 172272177 335066368 43 1 2 (by decide +kernel)
  have h757 := power 172272177 335066368 47 1 2 (by decide +kernel)
  have h758 := power 172272177 335066368 53 1 2 (by decide +kernel)
  have h759 := power 172272177 335066368 59 1 2 (by decide +kernel)
  have h760 := power 172272177 335066368 61 1 2 (by decide +kernel)
  have h761 := power 172272177 335066368 67 1 2 (by decide +kernel)
  have h762 := scan 172272177 335066368 69 3 (by decide +kernel)
  have h763 := split_prime (n := 172272177) (s := 335066368) (p := 67) (r := 2) (by decide) h762 (fun _ => h761)
  have h764 := split_prime (n := 172272177) (s := 335066368) (p := 65) (r := 2) (by decide) h763 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h765 := split_prime (n := 172272177) (s := 335066368) (p := 63) (r := 2) (by decide) h764 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h766 := split_prime (n := 172272177) (s := 335066368) (p := 61) (r := 2) (by decide) h765 (fun _ => h760)
  have h767 := split_prime (n := 172272177) (s := 335066368) (p := 59) (r := 2) (by decide) h766 (fun _ => h759)
  have h768 := split_prime (n := 172272177) (s := 335066368) (p := 57) (r := 2) (by decide) h767 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h769 := split_prime (n := 172272177) (s := 335066368) (p := 55) (r := 2) (by decide) h768 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h770 := split_prime (n := 172272177) (s := 335066368) (p := 53) (r := 2) (by decide) h769 (fun _ => h758)
  have h771 := split_prime (n := 172272177) (s := 335066368) (p := 51) (r := 2) (by decide) h770 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h772 := split_prime (n := 172272177) (s := 335066368) (p := 49) (r := 2) (by decide) h771 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h773 := split_prime (n := 172272177) (s := 335066368) (p := 47) (r := 2) (by decide) h772 (fun _ => h757)
  have h774 := split_prime (n := 172272177) (s := 335066368) (p := 45) (r := 2) (by decide) h773 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h775 := split_prime (n := 172272177) (s := 335066368) (p := 43) (r := 2) (by decide) h774 (fun _ => h756)
  have h776 := split_prime (n := 172272177) (s := 335066368) (p := 41) (r := 2) (by decide) h775 (fun _ => h755)
  have h777 := split_prime (n := 172272177) (s := 335066368) (p := 39) (r := 2) (by decide) h776 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h778 := split_prime (n := 172272177) (s := 335066368) (p := 37) (r := 2) (by decide) h777 (fun _ => h754)
  have h779 := split_jump (n := 172272177) (s := 335066368) (p := 33) (B := 35) (r := 2) (by decide) (by decide) h778
  have h780 := power 5557167 10470824 31 2 3 (by decide +kernel)
  have h781 := split_power (n := 5557167) (s := 10470824) (p := 31) (e := 1) (r := 3) h779 h780
  have h782 := power 205615179 397891312 41 1 2 (by decide +kernel)
  have h783 := power 205615179 397891312 43 1 2 (by decide +kernel)
  have h784 := power 205615179 397891312 47 1 2 (by decide +kernel)
  have h785 := power 205615179 397891312 53 1 2 (by decide +kernel)
  have h786 := power 205615179 397891312 59 1 2 (by decide +kernel)
  have h787 := scan 205615179 397891312 61 3 (by decide +kernel)
  have h788 := split_prime (n := 205615179) (s := 397891312) (p := 59) (r := 2) (by decide) h787 (fun _ => h786)
  have h789 := split_prime (n := 205615179) (s := 397891312) (p := 57) (r := 2) (by decide) h788 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h790 := split_prime (n := 205615179) (s := 397891312) (p := 55) (r := 2) (by decide) h789 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h791 := split_prime (n := 205615179) (s := 397891312) (p := 53) (r := 2) (by decide) h790 (fun _ => h785)
  have h792 := split_prime (n := 205615179) (s := 397891312) (p := 51) (r := 2) (by decide) h791 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h793 := split_prime (n := 205615179) (s := 397891312) (p := 49) (r := 2) (by decide) h792 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h794 := split_prime (n := 205615179) (s := 397891312) (p := 47) (r := 2) (by decide) h793 (fun _ => h784)
  have h795 := split_prime (n := 205615179) (s := 397891312) (p := 45) (r := 2) (by decide) h794 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h796 := split_prime (n := 205615179) (s := 397891312) (p := 43) (r := 2) (by decide) h795 (fun _ => h783)
  have h797 := split_prime (n := 205615179) (s := 397891312) (p := 41) (r := 2) (by decide) h796 (fun _ => h782)
  have h798 := split_prime (n := 205615179) (s := 397891312) (p := 39) (r := 2) (by decide) h797 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h799 := power 5557167 10470824 37 2 3 (by decide +kernel)
  have h800 := split_power (n := 5557167) (s := 10470824) (p := 37) (e := 1) (r := 3) h798 h799
  have h801 := scan 227843847 439774608 43 3 (by decide +kernel)
  have h802 := power 5557167 10470824 41 2 3 (by decide +kernel)
  have h803 := split_power (n := 5557167) (s := 10470824) (p := 41) (e := 1) (r := 3) h801 h802
  have h804 := power 5557167 10470824 43 1 3 (by decide +kernel)
  have h805 := power 5557167 10470824 47 1 3 (by decide +kernel)
  have h806 := scan 5557167 10470824 49 4 (by decide +kernel)
  have h807 := split_prime (n := 5557167) (s := 10470824) (p := 47) (r := 3) (by decide) h806 (fun _ => h805)
  have h808 := split_prime (n := 5557167) (s := 10470824) (p := 45) (r := 3) (by decide) h807 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h809 := split_prime (n := 5557167) (s := 10470824) (p := 43) (r := 3) (by decide) h808 (fun _ => h804)
  have h810 := split_prime (n := 5557167) (s := 10470824) (p := 41) (r := 3) (by decide) h809 (fun _ => h803)
  have h811 := split_prime (n := 5557167) (s := 10470824) (p := 39) (r := 3) (by decide) h810 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h812 := split_prime (n := 5557167) (s := 10470824) (p := 37) (r := 3) (by decide) h811 (fun _ => h800)
  have h813 := split_prime (n := 5557167) (s := 10470824) (p := 35) (r := 3) (by decide) h812 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h814 := split_prime (n := 5557167) (s := 10470824) (p := 33) (r := 3) (by decide) h813 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h815 := split_prime (n := 5557167) (s := 10470824) (p := 31) (r := 3) (by decide) h814 (fun _ => h781)
  have h816 := split_prime (n := 5557167) (s := 10470824) (p := 29) (r := 3) (by decide) h815 (fun _ => h753)
  have h817 := split_prime (n := 5557167) (s := 10470824) (p := 27) (r := 3) (by decide) h816 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h818 := split_prime (n := 5557167) (s := 10470824) (p := 25) (r := 3) (by decide) h817 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h819 := split_prime (n := 5557167) (s := 10470824) (p := 23) (r := 3) (by decide) h818 (fun _ => h727)
  have h820 := split_prime (n := 5557167) (s := 10470824) (p := 21) (r := 3) (by decide) h819 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h821 := split_prime (n := 5557167) (s := 10470824) (p := 19) (r := 3) (by decide) h820 (fun _ => h673)
  have h822 := split_prime (n := 5557167) (s := 10470824) (p := 17) (r := 3) (by decide) h821 (fun _ => h672)
  have h823 := split_jump (n := 5557167) (s := 10470824) (p := 13) (B := 15) (r := 3) (by decide) (by decide) h822
  have h824 := power 61128837 115257792 17 1 3 (by decide +kernel)
  have h825 := power 61128837 115257792 19 1 3 (by decide +kernel)
  have h826 := power 61128837 115257792 23 1 3 (by decide +kernel)
  have h827 := power 61128837 115257792 29 1 3 (by decide +kernel)
  have h828 := power 1894993947 3688249344 37 1 2 (by decide +kernel)
  have h829 := power 1894993947 3688249344 41 1 2 (by decide +kernel)
  have h830 := power 1894993947 3688249344 43 1 2 (by decide +kernel)
  have h831 := power 1894993947 3688249344 47 1 2 (by decide +kernel)
  have h832 := power 1894993947 3688249344 53 1 2 (by decide +kernel)
  have h833 := power 1894993947 3688249344 59 1 2 (by decide +kernel)
  have h834 := scan 1894993947 3688249344 61 3 (by decide +kernel)
  have h835 := split_prime (n := 1894993947) (s := 3688249344) (p := 59) (r := 2) (by decide) h834 (fun _ => h833)
  have h836 := split_prime (n := 1894993947) (s := 3688249344) (p := 57) (r := 2) (by decide) h835 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h837 := split_prime (n := 1894993947) (s := 3688249344) (p := 55) (r := 2) (by decide) h836 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h838 := split_prime (n := 1894993947) (s := 3688249344) (p := 53) (r := 2) (by decide) h837 (fun _ => h832)
  have h839 := split_prime (n := 1894993947) (s := 3688249344) (p := 51) (r := 2) (by decide) h838 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h840 := split_prime (n := 1894993947) (s := 3688249344) (p := 49) (r := 2) (by decide) h839 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h841 := split_prime (n := 1894993947) (s := 3688249344) (p := 47) (r := 2) (by decide) h840 (fun _ => h831)
  have h842 := split_prime (n := 1894993947) (s := 3688249344) (p := 45) (r := 2) (by decide) h841 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h843 := split_prime (n := 1894993947) (s := 3688249344) (p := 43) (r := 2) (by decide) h842 (fun _ => h830)
  have h844 := split_prime (n := 1894993947) (s := 3688249344) (p := 41) (r := 2) (by decide) h843 (fun _ => h829)
  have h845 := split_prime (n := 1894993947) (s := 3688249344) (p := 39) (r := 2) (by decide) h844 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h846 := split_prime (n := 1894993947) (s := 3688249344) (p := 37) (r := 2) (by decide) h845 (fun _ => h828)
  have h847 := split_jump (n := 1894993947) (s := 3688249344) (p := 33) (B := 35) (r := 2) (by decide) (by decide) h846
  have h848 := power 61128837 115257792 31 2 3 (by decide +kernel)
  have h849 := split_power (n := 61128837) (s := 115257792) (p := 31) (e := 1) (r := 3) h847 h848
  have h850 := power 61128837 115257792 37 1 3 (by decide +kernel)
  have h851 := scan 61128837 115257792 39 4 (by decide +kernel)
  have h852 := split_prime (n := 61128837) (s := 115257792) (p := 37) (r := 3) (by decide) h851 (fun _ => h850)
  have h853 := split_prime (n := 61128837) (s := 115257792) (p := 35) (r := 3) (by decide) h852 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h854 := split_prime (n := 61128837) (s := 115257792) (p := 33) (r := 3) (by decide) h853 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h855 := split_prime (n := 61128837) (s := 115257792) (p := 31) (r := 3) (by decide) h854 (fun _ => h849)
  have h856 := split_prime (n := 61128837) (s := 115257792) (p := 29) (r := 3) (by decide) h855 (fun _ => h827)
  have h857 := split_prime (n := 61128837) (s := 115257792) (p := 27) (r := 3) (by decide) h856 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h858 := split_prime (n := 61128837) (s := 115257792) (p := 25) (r := 3) (by decide) h857 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h859 := split_prime (n := 61128837) (s := 115257792) (p := 23) (r := 3) (by decide) h858 (fun _ => h826)
  have h860 := split_prime (n := 61128837) (s := 115257792) (p := 21) (r := 3) (by decide) h859 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h861 := split_prime (n := 61128837) (s := 115257792) (p := 19) (r := 3) (by decide) h860 (fun _ => h825)
  have h862 := split_prime (n := 61128837) (s := 115257792) (p := 17) (r := 3) (by decide) h861 (fun _ => h824)
  have h863 := split_jump (n := 61128837) (s := 115257792) (p := 13) (B := 15) (r := 3) (by decide) (by decide) h862
  have h864 := power 672417207 1267914440 17 1 3 (by decide +kernel)
  have h865 := power 672417207 1267914440 19 1 3 (by decide +kernel)
  have h866 := power 672417207 1267914440 23 1 3 (by decide +kernel)
  have h867 := power 672417207 1267914440 29 1 3 (by decide +kernel)
  have h868 := power 672417207 1267914440 31 1 3 (by decide +kernel)
  have h869 := power 672417207 1267914440 37 1 3 (by decide +kernel)
  have h870 := scan 672417207 1267914440 39 4 (by decide +kernel)
  have h871 := split_prime (n := 672417207) (s := 1267914440) (p := 37) (r := 3) (by decide) h870 (fun _ => h869)
  have h872 := split_prime (n := 672417207) (s := 1267914440) (p := 35) (r := 3) (by decide) h871 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h873 := split_prime (n := 672417207) (s := 1267914440) (p := 33) (r := 3) (by decide) h872 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h874 := split_prime (n := 672417207) (s := 1267914440) (p := 31) (r := 3) (by decide) h873 (fun _ => h868)
  have h875 := split_prime (n := 672417207) (s := 1267914440) (p := 29) (r := 3) (by decide) h874 (fun _ => h867)
  have h876 := split_prime (n := 672417207) (s := 1267914440) (p := 27) (r := 3) (by decide) h875 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h877 := split_prime (n := 672417207) (s := 1267914440) (p := 25) (r := 3) (by decide) h876 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h878 := split_prime (n := 672417207) (s := 1267914440) (p := 23) (r := 3) (by decide) h877 (fun _ => h866)
  have h879 := split_prime (n := 672417207) (s := 1267914440) (p := 21) (r := 3) (by decide) h878 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h880 := split_prime (n := 672417207) (s := 1267914440) (p := 19) (r := 3) (by decide) h879 (fun _ => h865)
  have h881 := split_prime (n := 672417207) (s := 1267914440) (p := 17) (r := 3) (by decide) h880 (fun _ => h864)
  have h882 := split_jump (n := 672417207) (s := 1267914440) (p := 13) (B := 15) (r := 3) (by decide) (by decide) h881
  have h883 := power 45927 78728 11 5 4 (by decide +kernel)
  have h884 := split_power (n := 45927) (s := 78728) (p := 11) (e := 4) (r := 4) h882 h883
  have h885 := split_power (n := 45927) (s := 78728) (p := 11) (e := 3) (r := 4) h863 h884
  have h886 := split_power (n := 45927) (s := 78728) (p := 11) (e := 2) (r := 4) h823 h885
  have h887 := split_power (n := 45927) (s := 78728) (p := 11) (e := 1) (r := 4) h671 h886
  have h888 := scan 10149867 19839456 19 3 (by decide +kernel)
  have h889 := power 172547739 338372944 53 1 2 (by decide +kernel)
  have h890 := power 172547739 338372944 59 1 2 (by decide +kernel)
  have h891 := power 172547739 338372944 61 1 2 (by decide +kernel)
  have h892 := power 172547739 338372944 67 1 2 (by decide +kernel)
  have h893 := power 172547739 338372944 71 1 2 (by decide +kernel)
  have h894 := power 172547739 338372944 73 1 2 (by decide +kernel)
  have h895 := scan 172547739 338372944 75 3 (by decide +kernel)
  have h896 := split_prime (n := 172547739) (s := 338372944) (p := 73) (r := 2) (by decide) h895 (fun _ => h894)
  have h897 := split_prime (n := 172547739) (s := 338372944) (p := 71) (r := 2) (by decide) h896 (fun _ => h893)
  have h898 := split_prime (n := 172547739) (s := 338372944) (p := 69) (r := 2) (by decide) h897 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h899 := split_prime (n := 172547739) (s := 338372944) (p := 67) (r := 2) (by decide) h898 (fun _ => h892)
  have h900 := split_prime (n := 172547739) (s := 338372944) (p := 65) (r := 2) (by decide) h899 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h901 := split_prime (n := 172547739) (s := 338372944) (p := 63) (r := 2) (by decide) h900 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h902 := split_prime (n := 172547739) (s := 338372944) (p := 61) (r := 2) (by decide) h901 (fun _ => h891)
  have h903 := split_prime (n := 172547739) (s := 338372944) (p := 59) (r := 2) (by decide) h902 (fun _ => h890)
  have h904 := split_prime (n := 172547739) (s := 338372944) (p := 57) (r := 2) (by decide) h903 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h905 := split_prime (n := 172547739) (s := 338372944) (p := 55) (r := 2) (by decide) h904 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h906 := split_prime (n := 172547739) (s := 338372944) (p := 53) (r := 2) (by decide) h905 (fun _ => h889)
  have h907 := split_prime (n := 172547739) (s := 338372944) (p := 51) (r := 2) (by decide) h906 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h908 := split_jump (n := 172547739) (s := 338372944) (p := 19) (B := 49) (r := 2) (by decide) (by decide) h907
  have h909 := power 597051 1102192 17 3 3 (by decide +kernel)
  have h910 := split_power (n := 597051) (s := 1102192) (p := 17) (e := 2) (r := 3) h908 h909
  have h911 := split_power (n := 597051) (s := 1102192) (p := 17) (e := 1) (r := 3) h888 h910
  have h912 := power 11343969 22043840 37 1 2 (by decide +kernel)
  have h913 := power 11343969 22043840 41 1 2 (by decide +kernel)
  have h914 := power 11343969 22043840 43 1 2 (by decide +kernel)
  have h915 := power 11343969 22043840 47 1 2 (by decide +kernel)
  have h916 := power 11343969 22043840 53 1 2 (by decide +kernel)
  have h917 := power 11343969 22043840 59 1 2 (by decide +kernel)
  have h918 := scan 11343969 22043840 61 3 (by decide +kernel)
  have h919 := split_prime (n := 11343969) (s := 22043840) (p := 59) (r := 2) (by decide) h918 (fun _ => h917)
  have h920 := split_prime (n := 11343969) (s := 22043840) (p := 57) (r := 2) (by decide) h919 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h921 := split_prime (n := 11343969) (s := 22043840) (p := 55) (r := 2) (by decide) h920 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h922 := split_prime (n := 11343969) (s := 22043840) (p := 53) (r := 2) (by decide) h921 (fun _ => h916)
  have h923 := split_prime (n := 11343969) (s := 22043840) (p := 51) (r := 2) (by decide) h922 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h924 := split_prime (n := 11343969) (s := 22043840) (p := 49) (r := 2) (by decide) h923 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h925 := split_prime (n := 11343969) (s := 22043840) (p := 47) (r := 2) (by decide) h924 (fun _ => h915)
  have h926 := split_prime (n := 11343969) (s := 22043840) (p := 45) (r := 2) (by decide) h925 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h927 := split_prime (n := 11343969) (s := 22043840) (p := 43) (r := 2) (by decide) h926 (fun _ => h914)
  have h928 := split_prime (n := 11343969) (s := 22043840) (p := 41) (r := 2) (by decide) h927 (fun _ => h913)
  have h929 := split_prime (n := 11343969) (s := 22043840) (p := 39) (r := 2) (by decide) h928 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h930 := split_prime (n := 11343969) (s := 22043840) (p := 37) (r := 2) (by decide) h929 (fun _ => h912)
  have h931 := split_prime (n := 11343969) (s := 22043840) (p := 35) (r := 2) (by decide) h930 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h932 := split_jump (n := 11343969) (s := 22043840) (p := 21) (B := 33) (r := 2) (by decide) (by decide) h931
  have h933 := power 597051 1102192 19 2 3 (by decide +kernel)
  have h934 := split_power (n := 597051) (s := 1102192) (p := 19) (e := 1) (r := 3) h932 h933
  have h935 := power 597051 1102192 23 1 3 (by decide +kernel)
  have h936 := power 597051 1102192 29 1 3 (by decide +kernel)
  have h937 := scan 597051 1102192 31 4 (by decide +kernel)
  have h938 := split_prime (n := 597051) (s := 1102192) (p := 29) (r := 3) (by decide) h937 (fun _ => h936)
  have h939 := split_prime (n := 597051) (s := 1102192) (p := 27) (r := 3) (by decide) h938 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h940 := split_prime (n := 597051) (s := 1102192) (p := 25) (r := 3) (by decide) h939 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h941 := split_prime (n := 597051) (s := 1102192) (p := 23) (r := 3) (by decide) h940 (fun _ => h935)
  have h942 := split_prime (n := 597051) (s := 1102192) (p := 21) (r := 3) (by decide) h941 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h943 := split_prime (n := 597051) (s := 1102192) (p := 19) (r := 3) (by decide) h942 (fun _ => h934)
  have h944 := split_prime (n := 597051) (s := 1102192) (p := 17) (r := 3) (by decide) h943 (fun _ => h911)
  have h945 := split_prime (n := 597051) (s := 1102192) (p := 15) (r := 3) (by decide) h944 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h946 := power 7761663 14407224 17 1 3 (by decide +kernel)
  have h947 := power 147471597 288144480 43 1 2 (by decide +kernel)
  have h948 := power 147471597 288144480 47 1 2 (by decide +kernel)
  have h949 := power 147471597 288144480 53 1 2 (by decide +kernel)
  have h950 := power 147471597 288144480 59 1 2 (by decide +kernel)
  have h951 := scan 147471597 288144480 61 3 (by decide +kernel)
  have h952 := split_prime (n := 147471597) (s := 288144480) (p := 59) (r := 2) (by decide) h951 (fun _ => h950)
  have h953 := split_prime (n := 147471597) (s := 288144480) (p := 57) (r := 2) (by decide) h952 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h954 := split_prime (n := 147471597) (s := 288144480) (p := 55) (r := 2) (by decide) h953 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h955 := split_prime (n := 147471597) (s := 288144480) (p := 53) (r := 2) (by decide) h954 (fun _ => h949)
  have h956 := split_prime (n := 147471597) (s := 288144480) (p := 51) (r := 2) (by decide) h955 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h957 := split_prime (n := 147471597) (s := 288144480) (p := 49) (r := 2) (by decide) h956 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h958 := split_prime (n := 147471597) (s := 288144480) (p := 47) (r := 2) (by decide) h957 (fun _ => h948)
  have h959 := split_prime (n := 147471597) (s := 288144480) (p := 45) (r := 2) (by decide) h958 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h960 := split_prime (n := 147471597) (s := 288144480) (p := 43) (r := 2) (by decide) h959 (fun _ => h947)
  have h961 := split_jump (n := 147471597) (s := 288144480) (p := 21) (B := 41) (r := 2) (by decide) (by decide) h960
  have h962 := power 7761663 14407224 19 2 3 (by decide +kernel)
  have h963 := split_power (n := 7761663) (s := 14407224) (p := 19) (e := 1) (r := 3) h961 h962
  have h964 := power 7761663 14407224 23 1 3 (by decide +kernel)
  have h965 := power 7761663 14407224 29 1 3 (by decide +kernel)
  have h966 := scan 7761663 14407224 31 4 (by decide +kernel)
  have h967 := split_prime (n := 7761663) (s := 14407224) (p := 29) (r := 3) (by decide) h966 (fun _ => h965)
  have h968 := split_prime (n := 7761663) (s := 14407224) (p := 27) (r := 3) (by decide) h967 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h969 := split_prime (n := 7761663) (s := 14407224) (p := 25) (r := 3) (by decide) h968 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h970 := split_prime (n := 7761663) (s := 14407224) (p := 23) (r := 3) (by decide) h969 (fun _ => h964)
  have h971 := split_prime (n := 7761663) (s := 14407224) (p := 21) (r := 3) (by decide) h970 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h972 := split_prime (n := 7761663) (s := 14407224) (p := 19) (r := 3) (by decide) h971 (fun _ => h963)
  have h973 := split_prime (n := 7761663) (s := 14407224) (p := 17) (r := 3) (by decide) h972 (fun _ => h946)
  have h974 := split_prime (n := 7761663) (s := 14407224) (p := 15) (r := 3) (by decide) h973 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h975 := scan 100901619 187372640 15 4 (by decide +kernel)
  have h976 := power 45927 78728 13 4 4 (by decide +kernel)
  have h977 := split_power (n := 45927) (s := 78728) (p := 13) (e := 3) (r := 4) h975 h976
  have h978 := split_power (n := 45927) (s := 78728) (p := 13) (e := 2) (r := 4) h974 h977
  have h979 := split_power (n := 45927) (s := 78728) (p := 13) (e := 1) (r := 4) h945 h978
  have h980 := power 341191683 680209920 313 1 1 (by decide +kernel)
  have h981 := power 341191683 680209920 317 1 1 (by decide +kernel)
  have h982 := power 341191683 680209920 331 1 1 (by decide +kernel)
  have h983 := power 341191683 680209920 337 1 1 (by decide +kernel)
  have h984 := power 341191683 680209920 347 1 1 (by decide +kernel)
  have h985 := power 341191683 680209920 349 1 1 (by decide +kernel)
  have h986 := power 341191683 680209920 353 1 1 (by decide +kernel)
  have h987 := power 341191683 680209920 359 1 1 (by decide +kernel)
  have h988 := power 341191683 680209920 367 1 1 (by decide +kernel)
  have h989 := power 341191683 680209920 373 1 1 (by decide +kernel)
  have h990 := power 341191683 680209920 379 1 1 (by decide +kernel)
  have h991 := power 341191683 680209920 383 1 1 (by decide +kernel)
  have h992 := power 341191683 680209920 389 1 1 (by decide +kernel)
  have h993 := power 341191683 680209920 397 1 1 (by decide +kernel)
  have h994 := power 341191683 680209920 401 1 1 (by decide +kernel)
  have h995 := power 341191683 680209920 409 1 1 (by decide +kernel)
  have h996 := power 341191683 680209920 419 1 1 (by decide +kernel)
  have h997 := power 341191683 680209920 421 1 1 (by decide +kernel)
  have h998 := power 341191683 680209920 431 1 1 (by decide +kernel)
  have h999 := power 341191683 680209920 433 1 1 (by decide +kernel)
  have h1000 := power 341191683 680209920 439 1 1 (by decide +kernel)
  have h1001 := power 341191683 680209920 443 1 1 (by decide +kernel)
  have h1002 := power 341191683 680209920 449 1 1 (by decide +kernel)
  have h1003 := power 341191683 680209920 457 1 1 (by decide +kernel)
  have h1004 := power 341191683 680209920 461 1 1 (by decide +kernel)
  have h1005 := power 341191683 680209920 463 1 1 (by decide +kernel)
  have h1006 := power 341191683 680209920 467 1 1 (by decide +kernel)
  have h1007 := power 341191683 680209920 479 1 1 (by decide +kernel)
  have h1008 := power 341191683 680209920 487 1 1 (by decide +kernel)
  have h1009 := power 341191683 680209920 491 1 1 (by decide +kernel)
  have h1010 := scan 341191683 680209920 493 2 (by decide +kernel)
  have h1011 := split_prime (n := 341191683) (s := 680209920) (p := 491) (r := 1) (by decide) h1010 (fun _ => h1009)
  have h1012 := split_prime (n := 341191683) (s := 680209920) (p := 489) (r := 1) (by decide) h1011 (fun hp => False.elim ((by decide : ¬ Nat.Prime 489) hp))
  have h1013 := split_prime (n := 341191683) (s := 680209920) (p := 487) (r := 1) (by decide) h1012 (fun _ => h1008)
  have h1014 := split_prime (n := 341191683) (s := 680209920) (p := 485) (r := 1) (by decide) h1013 (fun hp => False.elim ((by decide : ¬ Nat.Prime 485) hp))
  have h1015 := split_prime (n := 341191683) (s := 680209920) (p := 483) (r := 1) (by decide) h1014 (fun hp => False.elim ((by decide : ¬ Nat.Prime 483) hp))
  have h1016 := split_prime (n := 341191683) (s := 680209920) (p := 481) (r := 1) (by decide) h1015 (fun hp => False.elim ((by decide : ¬ Nat.Prime 481) hp))
  have h1017 := split_prime (n := 341191683) (s := 680209920) (p := 479) (r := 1) (by decide) h1016 (fun _ => h1007)
  have h1018 := split_prime (n := 341191683) (s := 680209920) (p := 477) (r := 1) (by decide) h1017 (fun hp => False.elim ((by decide : ¬ Nat.Prime 477) hp))
  have h1019 := split_prime (n := 341191683) (s := 680209920) (p := 475) (r := 1) (by decide) h1018 (fun hp => False.elim ((by decide : ¬ Nat.Prime 475) hp))
  have h1020 := split_prime (n := 341191683) (s := 680209920) (p := 473) (r := 1) (by decide) h1019 (fun hp => False.elim ((by decide : ¬ Nat.Prime 473) hp))
  have h1021 := split_prime (n := 341191683) (s := 680209920) (p := 471) (r := 1) (by decide) h1020 (fun hp => False.elim ((by decide : ¬ Nat.Prime 471) hp))
  have h1022 := split_prime (n := 341191683) (s := 680209920) (p := 469) (r := 1) (by decide) h1021 (fun hp => False.elim ((by decide : ¬ Nat.Prime 469) hp))
  have h1023 := split_prime (n := 341191683) (s := 680209920) (p := 467) (r := 1) (by decide) h1022 (fun _ => h1006)
  have h1024 := split_prime (n := 341191683) (s := 680209920) (p := 465) (r := 1) (by decide) h1023 (fun hp => False.elim ((by decide : ¬ Nat.Prime 465) hp))
  have h1025 := split_prime (n := 341191683) (s := 680209920) (p := 463) (r := 1) (by decide) h1024 (fun _ => h1005)
  have h1026 := split_prime (n := 341191683) (s := 680209920) (p := 461) (r := 1) (by decide) h1025 (fun _ => h1004)
  have h1027 := split_prime (n := 341191683) (s := 680209920) (p := 459) (r := 1) (by decide) h1026 (fun hp => False.elim ((by decide : ¬ Nat.Prime 459) hp))
  have h1028 := split_prime (n := 341191683) (s := 680209920) (p := 457) (r := 1) (by decide) h1027 (fun _ => h1003)
  have h1029 := split_prime (n := 341191683) (s := 680209920) (p := 455) (r := 1) (by decide) h1028 (fun hp => False.elim ((by decide : ¬ Nat.Prime 455) hp))
  have h1030 := split_prime (n := 341191683) (s := 680209920) (p := 453) (r := 1) (by decide) h1029 (fun hp => False.elim ((by decide : ¬ Nat.Prime 453) hp))
  have h1031 := split_prime (n := 341191683) (s := 680209920) (p := 451) (r := 1) (by decide) h1030 (fun hp => False.elim ((by decide : ¬ Nat.Prime 451) hp))
  have h1032 := split_prime (n := 341191683) (s := 680209920) (p := 449) (r := 1) (by decide) h1031 (fun _ => h1002)
  have h1033 := split_prime (n := 341191683) (s := 680209920) (p := 447) (r := 1) (by decide) h1032 (fun hp => False.elim ((by decide : ¬ Nat.Prime 447) hp))
  have h1034 := split_prime (n := 341191683) (s := 680209920) (p := 445) (r := 1) (by decide) h1033 (fun hp => False.elim ((by decide : ¬ Nat.Prime 445) hp))
  have h1035 := split_prime (n := 341191683) (s := 680209920) (p := 443) (r := 1) (by decide) h1034 (fun _ => h1001)
  have h1036 := split_prime (n := 341191683) (s := 680209920) (p := 441) (r := 1) (by decide) h1035 (fun hp => False.elim ((by decide : ¬ Nat.Prime 441) hp))
  have h1037 := split_prime (n := 341191683) (s := 680209920) (p := 439) (r := 1) (by decide) h1036 (fun _ => h1000)
  have h1038 := split_prime (n := 341191683) (s := 680209920) (p := 437) (r := 1) (by decide) h1037 (fun hp => False.elim ((by decide : ¬ Nat.Prime 437) hp))
  have h1039 := split_prime (n := 341191683) (s := 680209920) (p := 435) (r := 1) (by decide) h1038 (fun hp => False.elim ((by decide : ¬ Nat.Prime 435) hp))
  have h1040 := split_prime (n := 341191683) (s := 680209920) (p := 433) (r := 1) (by decide) h1039 (fun _ => h999)
  have h1041 := split_prime (n := 341191683) (s := 680209920) (p := 431) (r := 1) (by decide) h1040 (fun _ => h998)
  have h1042 := split_prime (n := 341191683) (s := 680209920) (p := 429) (r := 1) (by decide) h1041 (fun hp => False.elim ((by decide : ¬ Nat.Prime 429) hp))
  have h1043 := split_prime (n := 341191683) (s := 680209920) (p := 427) (r := 1) (by decide) h1042 (fun hp => False.elim ((by decide : ¬ Nat.Prime 427) hp))
  have h1044 := split_prime (n := 341191683) (s := 680209920) (p := 425) (r := 1) (by decide) h1043 (fun hp => False.elim ((by decide : ¬ Nat.Prime 425) hp))
  have h1045 := split_prime (n := 341191683) (s := 680209920) (p := 423) (r := 1) (by decide) h1044 (fun hp => False.elim ((by decide : ¬ Nat.Prime 423) hp))
  have h1046 := split_prime (n := 341191683) (s := 680209920) (p := 421) (r := 1) (by decide) h1045 (fun _ => h997)
  have h1047 := split_prime (n := 341191683) (s := 680209920) (p := 419) (r := 1) (by decide) h1046 (fun _ => h996)
  have h1048 := split_prime (n := 341191683) (s := 680209920) (p := 417) (r := 1) (by decide) h1047 (fun hp => False.elim ((by decide : ¬ Nat.Prime 417) hp))
  have h1049 := split_prime (n := 341191683) (s := 680209920) (p := 415) (r := 1) (by decide) h1048 (fun hp => False.elim ((by decide : ¬ Nat.Prime 415) hp))
  have h1050 := split_prime (n := 341191683) (s := 680209920) (p := 413) (r := 1) (by decide) h1049 (fun hp => False.elim ((by decide : ¬ Nat.Prime 413) hp))
  have h1051 := split_prime (n := 341191683) (s := 680209920) (p := 411) (r := 1) (by decide) h1050 (fun hp => False.elim ((by decide : ¬ Nat.Prime 411) hp))
  have h1052 := split_prime (n := 341191683) (s := 680209920) (p := 409) (r := 1) (by decide) h1051 (fun _ => h995)
  have h1053 := split_prime (n := 341191683) (s := 680209920) (p := 407) (r := 1) (by decide) h1052 (fun hp => False.elim ((by decide : ¬ Nat.Prime 407) hp))
  have h1054 := split_prime (n := 341191683) (s := 680209920) (p := 405) (r := 1) (by decide) h1053 (fun hp => False.elim ((by decide : ¬ Nat.Prime 405) hp))
  have h1055 := split_prime (n := 341191683) (s := 680209920) (p := 403) (r := 1) (by decide) h1054 (fun hp => False.elim ((by decide : ¬ Nat.Prime 403) hp))
  have h1056 := split_prime (n := 341191683) (s := 680209920) (p := 401) (r := 1) (by decide) h1055 (fun _ => h994)
  have h1057 := split_prime (n := 341191683) (s := 680209920) (p := 399) (r := 1) (by decide) h1056 (fun hp => False.elim ((by decide : ¬ Nat.Prime 399) hp))
  have h1058 := split_prime (n := 341191683) (s := 680209920) (p := 397) (r := 1) (by decide) h1057 (fun _ => h993)
  have h1059 := split_prime (n := 341191683) (s := 680209920) (p := 395) (r := 1) (by decide) h1058 (fun hp => False.elim ((by decide : ¬ Nat.Prime 395) hp))
  have h1060 := split_prime (n := 341191683) (s := 680209920) (p := 393) (r := 1) (by decide) h1059 (fun hp => False.elim ((by decide : ¬ Nat.Prime 393) hp))
  have h1061 := split_prime (n := 341191683) (s := 680209920) (p := 391) (r := 1) (by decide) h1060 (fun hp => False.elim ((by decide : ¬ Nat.Prime 391) hp))
  have h1062 := split_prime (n := 341191683) (s := 680209920) (p := 389) (r := 1) (by decide) h1061 (fun _ => h992)
  have h1063 := split_prime (n := 341191683) (s := 680209920) (p := 387) (r := 1) (by decide) h1062 (fun hp => False.elim ((by decide : ¬ Nat.Prime 387) hp))
  have h1064 := split_prime (n := 341191683) (s := 680209920) (p := 385) (r := 1) (by decide) h1063 (fun hp => False.elim ((by decide : ¬ Nat.Prime 385) hp))
  have h1065 := split_prime (n := 341191683) (s := 680209920) (p := 383) (r := 1) (by decide) h1064 (fun _ => h991)
  have h1066 := split_prime (n := 341191683) (s := 680209920) (p := 381) (r := 1) (by decide) h1065 (fun hp => False.elim ((by decide : ¬ Nat.Prime 381) hp))
  have h1067 := split_prime (n := 341191683) (s := 680209920) (p := 379) (r := 1) (by decide) h1066 (fun _ => h990)
  have h1068 := split_prime (n := 341191683) (s := 680209920) (p := 377) (r := 1) (by decide) h1067 (fun hp => False.elim ((by decide : ¬ Nat.Prime 377) hp))
  have h1069 := split_prime (n := 341191683) (s := 680209920) (p := 375) (r := 1) (by decide) h1068 (fun hp => False.elim ((by decide : ¬ Nat.Prime 375) hp))
  have h1070 := split_prime (n := 341191683) (s := 680209920) (p := 373) (r := 1) (by decide) h1069 (fun _ => h989)
  have h1071 := split_prime (n := 341191683) (s := 680209920) (p := 371) (r := 1) (by decide) h1070 (fun hp => False.elim ((by decide : ¬ Nat.Prime 371) hp))
  have h1072 := split_prime (n := 341191683) (s := 680209920) (p := 369) (r := 1) (by decide) h1071 (fun hp => False.elim ((by decide : ¬ Nat.Prime 369) hp))
  have h1073 := split_prime (n := 341191683) (s := 680209920) (p := 367) (r := 1) (by decide) h1072 (fun _ => h988)
  have h1074 := split_prime (n := 341191683) (s := 680209920) (p := 365) (r := 1) (by decide) h1073 (fun hp => False.elim ((by decide : ¬ Nat.Prime 365) hp))
  have h1075 := split_prime (n := 341191683) (s := 680209920) (p := 363) (r := 1) (by decide) h1074 (fun hp => False.elim ((by decide : ¬ Nat.Prime 363) hp))
  have h1076 := split_prime (n := 341191683) (s := 680209920) (p := 361) (r := 1) (by decide) h1075 (fun hp => False.elim ((by decide : ¬ Nat.Prime 361) hp))
  have h1077 := split_prime (n := 341191683) (s := 680209920) (p := 359) (r := 1) (by decide) h1076 (fun _ => h987)
  have h1078 := split_prime (n := 341191683) (s := 680209920) (p := 357) (r := 1) (by decide) h1077 (fun hp => False.elim ((by decide : ¬ Nat.Prime 357) hp))
  have h1079 := split_prime (n := 341191683) (s := 680209920) (p := 355) (r := 1) (by decide) h1078 (fun hp => False.elim ((by decide : ¬ Nat.Prime 355) hp))
  have h1080 := split_prime (n := 341191683) (s := 680209920) (p := 353) (r := 1) (by decide) h1079 (fun _ => h986)
  have h1081 := split_prime (n := 341191683) (s := 680209920) (p := 351) (r := 1) (by decide) h1080 (fun hp => False.elim ((by decide : ¬ Nat.Prime 351) hp))
  have h1082 := split_prime (n := 341191683) (s := 680209920) (p := 349) (r := 1) (by decide) h1081 (fun _ => h985)
  have h1083 := split_prime (n := 341191683) (s := 680209920) (p := 347) (r := 1) (by decide) h1082 (fun _ => h984)
  have h1084 := split_prime (n := 341191683) (s := 680209920) (p := 345) (r := 1) (by decide) h1083 (fun hp => False.elim ((by decide : ¬ Nat.Prime 345) hp))
  have h1085 := split_prime (n := 341191683) (s := 680209920) (p := 343) (r := 1) (by decide) h1084 (fun hp => False.elim ((by decide : ¬ Nat.Prime 343) hp))
  have h1086 := split_prime (n := 341191683) (s := 680209920) (p := 341) (r := 1) (by decide) h1085 (fun hp => False.elim ((by decide : ¬ Nat.Prime 341) hp))
  have h1087 := split_prime (n := 341191683) (s := 680209920) (p := 339) (r := 1) (by decide) h1086 (fun hp => False.elim ((by decide : ¬ Nat.Prime 339) hp))
  have h1088 := split_prime (n := 341191683) (s := 680209920) (p := 337) (r := 1) (by decide) h1087 (fun _ => h983)
  have h1089 := split_prime (n := 341191683) (s := 680209920) (p := 335) (r := 1) (by decide) h1088 (fun hp => False.elim ((by decide : ¬ Nat.Prime 335) hp))
  have h1090 := split_prime (n := 341191683) (s := 680209920) (p := 333) (r := 1) (by decide) h1089 (fun hp => False.elim ((by decide : ¬ Nat.Prime 333) hp))
  have h1091 := split_prime (n := 341191683) (s := 680209920) (p := 331) (r := 1) (by decide) h1090 (fun _ => h982)
  have h1092 := split_prime (n := 341191683) (s := 680209920) (p := 329) (r := 1) (by decide) h1091 (fun hp => False.elim ((by decide : ¬ Nat.Prime 329) hp))
  have h1093 := split_prime (n := 341191683) (s := 680209920) (p := 327) (r := 1) (by decide) h1092 (fun hp => False.elim ((by decide : ¬ Nat.Prime 327) hp))
  have h1094 := split_prime (n := 341191683) (s := 680209920) (p := 325) (r := 1) (by decide) h1093 (fun hp => False.elim ((by decide : ¬ Nat.Prime 325) hp))
  have h1095 := split_prime (n := 341191683) (s := 680209920) (p := 323) (r := 1) (by decide) h1094 (fun hp => False.elim ((by decide : ¬ Nat.Prime 323) hp))
  have h1096 := split_prime (n := 341191683) (s := 680209920) (p := 321) (r := 1) (by decide) h1095 (fun hp => False.elim ((by decide : ¬ Nat.Prime 321) hp))
  have h1097 := split_prime (n := 341191683) (s := 680209920) (p := 319) (r := 1) (by decide) h1096 (fun hp => False.elim ((by decide : ¬ Nat.Prime 319) hp))
  have h1098 := split_prime (n := 341191683) (s := 680209920) (p := 317) (r := 1) (by decide) h1097 (fun _ => h981)
  have h1099 := split_prime (n := 341191683) (s := 680209920) (p := 315) (r := 1) (by decide) h1098 (fun hp => False.elim ((by decide : ¬ Nat.Prime 315) hp))
  have h1100 := split_prime (n := 341191683) (s := 680209920) (p := 313) (r := 1) (by decide) h1099 (fun _ => h980)
  have h1101 := split_jump (n := 341191683) (s := 680209920) (p := 25) (B := 311) (r := 1) (by decide) (by decide) h1100
  have h1102 := power 14834421 28342080 23 2 2 (by decide +kernel)
  have h1103 := split_power (n := 14834421) (s := 28342080) (p := 23) (e := 1) (r := 2) h1101 h1102
  have h1104 := power 14834421 28342080 29 1 2 (by decide +kernel)
  have h1105 := power 14834421 28342080 31 1 2 (by decide +kernel)
  have h1106 := scan 14834421 28342080 33 3 (by decide +kernel)
  have h1107 := split_prime (n := 14834421) (s := 28342080) (p := 31) (r := 2) (by decide) h1106 (fun _ => h1105)
  have h1108 := split_prime (n := 14834421) (s := 28342080) (p := 29) (r := 2) (by decide) h1107 (fun _ => h1104)
  have h1109 := split_prime (n := 14834421) (s := 28342080) (p := 27) (r := 2) (by decide) h1108 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1110 := split_prime (n := 14834421) (s := 28342080) (p := 25) (r := 2) (by decide) h1109 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1111 := split_prime (n := 14834421) (s := 28342080) (p := 23) (r := 2) (by decide) h1110 (fun _ => h1103)
  have h1112 := split_jump (n := 14834421) (s := 28342080) (p := 21) (B := 21) (r := 2) (by decide) (by decide) h1111
  have h1113 := scan 281853999 539916624 21 3 (by decide +kernel)
  have h1114 := power 780759 1417104 19 3 3 (by decide +kernel)
  have h1115 := split_power (n := 780759) (s := 1417104) (p := 19) (e := 2) (r := 3) h1113 h1114
  have h1116 := split_power (n := 780759) (s := 1417104) (p := 19) (e := 1) (r := 3) h1112 h1115
  have h1117 := scan 17957457 34010496 25 3 (by decide +kernel)
  have h1118 := power 780759 1417104 23 2 3 (by decide +kernel)
  have h1119 := split_power (n := 780759) (s := 1417104) (p := 23) (e := 1) (r := 3) h1117 h1118
  have h1120 := scan 780759 1417104 25 4 (by decide +kernel)
  have h1121 := split_prime (n := 780759) (s := 1417104) (p := 23) (r := 3) (by decide) h1120 (fun _ => h1119)
  have h1122 := split_prime (n := 780759) (s := 1417104) (p := 21) (r := 3) (by decide) h1121 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h1123 := split_prime (n := 780759) (s := 1417104) (p := 19) (r := 3) (by decide) h1122 (fun _ => h1116)
  have h1124 := power 252185157 483389920 29 1 2 (by decide +kernel)
  have h1125 := power 252185157 483389920 31 1 2 (by decide +kernel)
  have h1126 := power 252185157 483389920 37 1 2 (by decide +kernel)
  have h1127 := power 252185157 483389920 41 1 2 (by decide +kernel)
  have h1128 := power 252185157 483389920 43 1 2 (by decide +kernel)
  have h1129 := scan 252185157 483389920 45 3 (by decide +kernel)
  have h1130 := split_prime (n := 252185157) (s := 483389920) (p := 43) (r := 2) (by decide) h1129 (fun _ => h1128)
  have h1131 := split_prime (n := 252185157) (s := 483389920) (p := 41) (r := 2) (by decide) h1130 (fun _ => h1127)
  have h1132 := split_prime (n := 252185157) (s := 483389920) (p := 39) (r := 2) (by decide) h1131 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h1133 := split_prime (n := 252185157) (s := 483389920) (p := 37) (r := 2) (by decide) h1132 (fun _ => h1126)
  have h1134 := split_prime (n := 252185157) (s := 483389920) (p := 35) (r := 2) (by decide) h1133 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h1135 := split_prime (n := 252185157) (s := 483389920) (p := 33) (r := 2) (by decide) h1134 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h1136 := split_prime (n := 252185157) (s := 483389920) (p := 31) (r := 2) (by decide) h1135 (fun _ => h1125)
  have h1137 := split_prime (n := 252185157) (s := 483389920) (p := 29) (r := 2) (by decide) h1136 (fun _ => h1124)
  have h1138 := split_prime (n := 252185157) (s := 483389920) (p := 27) (r := 2) (by decide) h1137 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1139 := split_prime (n := 252185157) (s := 483389920) (p := 25) (r := 2) (by decide) h1138 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1140 := split_jump (n := 252185157) (s := 483389920) (p := 21) (B := 23) (r := 2) (by decide) (by decide) h1139
  have h1141 := power 13272903 24169496 19 2 3 (by decide +kernel)
  have h1142 := split_power (n := 13272903) (s := 24169496) (p := 19) (e := 1) (r := 3) h1140 h1141
  have h1143 := power 305276769 580067904 29 1 2 (by decide +kernel)
  have h1144 := scan 305276769 580067904 31 3 (by decide +kernel)
  have h1145 := split_prime (n := 305276769) (s := 580067904) (p := 29) (r := 2) (by decide) h1144 (fun _ => h1143)
  have h1146 := split_prime (n := 305276769) (s := 580067904) (p := 27) (r := 2) (by decide) h1145 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1147 := split_prime (n := 305276769) (s := 580067904) (p := 25) (r := 2) (by decide) h1146 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1148 := power 13272903 24169496 23 2 3 (by decide +kernel)
  have h1149 := split_power (n := 13272903) (s := 24169496) (p := 23) (e := 1) (r := 3) h1147 h1148
  have h1150 := power 13272903 24169496 29 1 3 (by decide +kernel)
  have h1151 := scan 13272903 24169496 31 4 (by decide +kernel)
  have h1152 := split_prime (n := 13272903) (s := 24169496) (p := 29) (r := 3) (by decide) h1151 (fun _ => h1150)
  have h1153 := split_prime (n := 13272903) (s := 24169496) (p := 27) (r := 3) (by decide) h1152 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1154 := split_prime (n := 13272903) (s := 24169496) (p := 25) (r := 3) (by decide) h1153 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1155 := split_prime (n := 13272903) (s := 24169496) (p := 23) (r := 3) (by decide) h1154 (fun _ => h1149)
  have h1156 := split_prime (n := 13272903) (s := 24169496) (p := 21) (r := 3) (by decide) h1155 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h1157 := split_prime (n := 13272903) (s := 24169496) (p := 19) (r := 3) (by decide) h1156 (fun _ => h1142)
  have h1158 := scan 225639351 410960160 19 4 (by decide +kernel)
  have h1159 := power 45927 78728 17 4 4 (by decide +kernel)
  have h1160 := split_power (n := 45927) (s := 78728) (p := 17) (e := 3) (r := 4) h1158 h1159
  have h1161 := split_power (n := 45927) (s := 78728) (p := 17) (e := 2) (r := 4) h1157 h1160
  have h1162 := split_power (n := 45927) (s := 78728) (p := 17) (e := 1) (r := 4) h1123 h1161
  have h1163 := power 20070099 37789440 29 1 2 (by decide +kernel)
  have h1164 := scan 20070099 37789440 31 3 (by decide +kernel)
  have h1165 := split_prime (n := 20070099) (s := 37789440) (p := 29) (r := 2) (by decide) h1164 (fun _ => h1163)
  have h1166 := split_prime (n := 20070099) (s := 37789440) (p := 27) (r := 2) (by decide) h1165 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1167 := split_prime (n := 20070099) (s := 37789440) (p := 25) (r := 2) (by decide) h1166 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1168 := power 872613 1574560 23 2 3 (by decide +kernel)
  have h1169 := split_power (n := 872613) (s := 1574560) (p := 23) (e := 1) (r := 3) h1167 h1168
  have h1170 := scan 872613 1574560 25 4 (by decide +kernel)
  have h1171 := split_prime (n := 872613) (s := 1574560) (p := 23) (r := 3) (by decide) h1170 (fun _ => h1169)
  have h1172 := split_prime (n := 872613) (s := 1574560) (p := 21) (r := 3) (by decide) h1171 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h1173 := power 16579647 29995368 23 1 3 (by decide +kernel)
  have h1174 := scan 16579647 29995368 25 4 (by decide +kernel)
  have h1175 := split_prime (n := 16579647) (s := 29995368) (p := 23) (r := 3) (by decide) h1174 (fun _ => h1173)
  have h1176 := split_prime (n := 16579647) (s := 29995368) (p := 21) (r := 3) (by decide) h1175 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h1177 := power 45927 78728 19 3 4 (by decide +kernel)
  have h1178 := split_power (n := 45927) (s := 78728) (p := 19) (e := 2) (r := 4) h1176 h1177
  have h1179 := split_power (n := 45927) (s := 78728) (p := 19) (e := 1) (r := 4) h1172 h1178
  have h1180 := scan 45927 78728 21 5 (by decide +kernel)
  have h1181 := split_prime (n := 45927) (s := 78728) (p := 19) (r := 4) (by decide) h1180 (fun _ => h1179)
  have h1182 := split_prime (n := 45927) (s := 78728) (p := 17) (r := 4) (by decide) h1181 (fun _ => h1162)
  have h1183 := split_prime (n := 45927) (s := 78728) (p := 15) (r := 4) (by decide) h1182 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h1184 := split_prime (n := 45927) (s := 78728) (p := 13) (r := 4) (by decide) h1183 (fun _ => h979)
  have h1185 := split_prime (n := 45927) (s := 78728) (p := 11) (r := 4) (by decide) h1184 (fun _ => h887)
  have h1186 := split_prime (n := 45927) (s := 78728) (p := 9) (r := 4) (by decide) h1185 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  exact h1186

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem multipleSevens : (State.power 6561 9841 7 2 5).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := power 3536379 6731244 23 1 3 (by decide +kernel)
  have h2 := power 102554991 201937320 67 1 2 (by decide +kernel)
  have h3 := power 102554991 201937320 71 1 2 (by decide +kernel)
  have h4 := power 102554991 201937320 73 1 2 (by decide +kernel)
  have h5 := power 102554991 201937320 79 1 2 (by decide +kernel)
  have h6 := power 102554991 201937320 83 1 2 (by decide +kernel)
  have h7 := power 102554991 201937320 89 1 2 (by decide +kernel)
  have h8 := power 102554991 201937320 97 1 2 (by decide +kernel)
  have h9 := power 102554991 201937320 101 1 2 (by decide +kernel)
  have h10 := power 102554991 201937320 103 1 2 (by decide +kernel)
  have h11 := power 102554991 201937320 107 1 2 (by decide +kernel)
  have h12 := power 102554991 201937320 109 1 2 (by decide +kernel)
  have h13 := power 102554991 201937320 113 1 2 (by decide +kernel)
  have h14 := power 102554991 201937320 127 1 2 (by decide +kernel)
  have h15 := scan 102554991 201937320 129 3 (by decide +kernel)
  have h16 := split_prime (n := 102554991) (s := 201937320) (p := 127) (r := 2) (by decide) h15 (fun _ => h14)
  have h17 := split_prime (n := 102554991) (s := 201937320) (p := 125) (r := 2) (by decide) h16 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h18 := split_prime (n := 102554991) (s := 201937320) (p := 123) (r := 2) (by decide) h17 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h19 := split_prime (n := 102554991) (s := 201937320) (p := 121) (r := 2) (by decide) h18 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h20 := split_prime (n := 102554991) (s := 201937320) (p := 119) (r := 2) (by decide) h19 (fun hp => False.elim ((by decide : ¬ Nat.Prime 119) hp))
  have h21 := split_prime (n := 102554991) (s := 201937320) (p := 117) (r := 2) (by decide) h20 (fun hp => False.elim ((by decide : ¬ Nat.Prime 117) hp))
  have h22 := split_prime (n := 102554991) (s := 201937320) (p := 115) (r := 2) (by decide) h21 (fun hp => False.elim ((by decide : ¬ Nat.Prime 115) hp))
  have h23 := split_prime (n := 102554991) (s := 201937320) (p := 113) (r := 2) (by decide) h22 (fun _ => h13)
  have h24 := split_prime (n := 102554991) (s := 201937320) (p := 111) (r := 2) (by decide) h23 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h25 := split_prime (n := 102554991) (s := 201937320) (p := 109) (r := 2) (by decide) h24 (fun _ => h12)
  have h26 := split_prime (n := 102554991) (s := 201937320) (p := 107) (r := 2) (by decide) h25 (fun _ => h11)
  have h27 := split_prime (n := 102554991) (s := 201937320) (p := 105) (r := 2) (by decide) h26 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h28 := split_prime (n := 102554991) (s := 201937320) (p := 103) (r := 2) (by decide) h27 (fun _ => h10)
  have h29 := split_prime (n := 102554991) (s := 201937320) (p := 101) (r := 2) (by decide) h28 (fun _ => h9)
  have h30 := split_prime (n := 102554991) (s := 201937320) (p := 99) (r := 2) (by decide) h29 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h31 := split_prime (n := 102554991) (s := 201937320) (p := 97) (r := 2) (by decide) h30 (fun _ => h8)
  have h32 := split_prime (n := 102554991) (s := 201937320) (p := 95) (r := 2) (by decide) h31 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h33 := split_prime (n := 102554991) (s := 201937320) (p := 93) (r := 2) (by decide) h32 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h34 := split_prime (n := 102554991) (s := 201937320) (p := 91) (r := 2) (by decide) h33 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h35 := split_prime (n := 102554991) (s := 201937320) (p := 89) (r := 2) (by decide) h34 (fun _ => h7)
  have h36 := split_prime (n := 102554991) (s := 201937320) (p := 87) (r := 2) (by decide) h35 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h37 := split_prime (n := 102554991) (s := 201937320) (p := 85) (r := 2) (by decide) h36 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h38 := split_prime (n := 102554991) (s := 201937320) (p := 83) (r := 2) (by decide) h37 (fun _ => h6)
  have h39 := split_prime (n := 102554991) (s := 201937320) (p := 81) (r := 2) (by decide) h38 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h40 := split_prime (n := 102554991) (s := 201937320) (p := 79) (r := 2) (by decide) h39 (fun _ => h5)
  have h41 := split_prime (n := 102554991) (s := 201937320) (p := 77) (r := 2) (by decide) h40 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h42 := split_prime (n := 102554991) (s := 201937320) (p := 75) (r := 2) (by decide) h41 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h43 := split_prime (n := 102554991) (s := 201937320) (p := 73) (r := 2) (by decide) h42 (fun _ => h4)
  have h44 := split_prime (n := 102554991) (s := 201937320) (p := 71) (r := 2) (by decide) h43 (fun _ => h3)
  have h45 := split_prime (n := 102554991) (s := 201937320) (p := 69) (r := 2) (by decide) h44 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h46 := split_prime (n := 102554991) (s := 201937320) (p := 67) (r := 2) (by decide) h45 (fun _ => h2)
  have h47 := split_prime (n := 102554991) (s := 201937320) (p := 65) (r := 2) (by decide) h46 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h48 := split_jump (n := 102554991) (s := 201937320) (p := 31) (B := 63) (r := 2) (by decide) (by decide) h47
  have h49 := power 3536379 6731244 29 2 3 (by decide +kernel)
  have h50 := split_power (n := 3536379) (s := 6731244) (p := 29) (e := 1) (r := 3) h48 h49
  have h51 := power 109627749 215399808 59 1 2 (by decide +kernel)
  have h52 := power 109627749 215399808 61 1 2 (by decide +kernel)
  have h53 := power 109627749 215399808 67 1 2 (by decide +kernel)
  have h54 := power 109627749 215399808 71 1 2 (by decide +kernel)
  have h55 := power 109627749 215399808 73 1 2 (by decide +kernel)
  have h56 := power 109627749 215399808 79 1 2 (by decide +kernel)
  have h57 := power 109627749 215399808 83 1 2 (by decide +kernel)
  have h58 := power 109627749 215399808 89 1 2 (by decide +kernel)
  have h59 := power 109627749 215399808 97 1 2 (by decide +kernel)
  have h60 := power 109627749 215399808 101 1 2 (by decide +kernel)
  have h61 := power 109627749 215399808 103 1 2 (by decide +kernel)
  have h62 := power 109627749 215399808 107 1 2 (by decide +kernel)
  have h63 := power 109627749 215399808 109 1 2 (by decide +kernel)
  have h64 := power 109627749 215399808 113 1 2 (by decide +kernel)
  have h65 := power 109627749 215399808 127 1 2 (by decide +kernel)
  have h66 := scan 109627749 215399808 129 3 (by decide +kernel)
  have h67 := split_prime (n := 109627749) (s := 215399808) (p := 127) (r := 2) (by decide) h66 (fun _ => h65)
  have h68 := split_prime (n := 109627749) (s := 215399808) (p := 125) (r := 2) (by decide) h67 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h69 := split_prime (n := 109627749) (s := 215399808) (p := 123) (r := 2) (by decide) h68 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h70 := split_prime (n := 109627749) (s := 215399808) (p := 121) (r := 2) (by decide) h69 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h71 := split_prime (n := 109627749) (s := 215399808) (p := 119) (r := 2) (by decide) h70 (fun hp => False.elim ((by decide : ¬ Nat.Prime 119) hp))
  have h72 := split_prime (n := 109627749) (s := 215399808) (p := 117) (r := 2) (by decide) h71 (fun hp => False.elim ((by decide : ¬ Nat.Prime 117) hp))
  have h73 := split_prime (n := 109627749) (s := 215399808) (p := 115) (r := 2) (by decide) h72 (fun hp => False.elim ((by decide : ¬ Nat.Prime 115) hp))
  have h74 := split_prime (n := 109627749) (s := 215399808) (p := 113) (r := 2) (by decide) h73 (fun _ => h64)
  have h75 := split_prime (n := 109627749) (s := 215399808) (p := 111) (r := 2) (by decide) h74 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h76 := split_prime (n := 109627749) (s := 215399808) (p := 109) (r := 2) (by decide) h75 (fun _ => h63)
  have h77 := split_prime (n := 109627749) (s := 215399808) (p := 107) (r := 2) (by decide) h76 (fun _ => h62)
  have h78 := split_prime (n := 109627749) (s := 215399808) (p := 105) (r := 2) (by decide) h77 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h79 := split_prime (n := 109627749) (s := 215399808) (p := 103) (r := 2) (by decide) h78 (fun _ => h61)
  have h80 := split_prime (n := 109627749) (s := 215399808) (p := 101) (r := 2) (by decide) h79 (fun _ => h60)
  have h81 := split_prime (n := 109627749) (s := 215399808) (p := 99) (r := 2) (by decide) h80 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h82 := split_prime (n := 109627749) (s := 215399808) (p := 97) (r := 2) (by decide) h81 (fun _ => h59)
  have h83 := split_prime (n := 109627749) (s := 215399808) (p := 95) (r := 2) (by decide) h82 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h84 := split_prime (n := 109627749) (s := 215399808) (p := 93) (r := 2) (by decide) h83 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h85 := split_prime (n := 109627749) (s := 215399808) (p := 91) (r := 2) (by decide) h84 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h86 := split_prime (n := 109627749) (s := 215399808) (p := 89) (r := 2) (by decide) h85 (fun _ => h58)
  have h87 := split_prime (n := 109627749) (s := 215399808) (p := 87) (r := 2) (by decide) h86 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h88 := split_prime (n := 109627749) (s := 215399808) (p := 85) (r := 2) (by decide) h87 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h89 := split_prime (n := 109627749) (s := 215399808) (p := 83) (r := 2) (by decide) h88 (fun _ => h57)
  have h90 := split_prime (n := 109627749) (s := 215399808) (p := 81) (r := 2) (by decide) h89 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h91 := split_prime (n := 109627749) (s := 215399808) (p := 79) (r := 2) (by decide) h90 (fun _ => h56)
  have h92 := split_prime (n := 109627749) (s := 215399808) (p := 77) (r := 2) (by decide) h91 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h93 := split_prime (n := 109627749) (s := 215399808) (p := 75) (r := 2) (by decide) h92 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h94 := split_prime (n := 109627749) (s := 215399808) (p := 73) (r := 2) (by decide) h93 (fun _ => h55)
  have h95 := split_prime (n := 109627749) (s := 215399808) (p := 71) (r := 2) (by decide) h94 (fun _ => h54)
  have h96 := split_prime (n := 109627749) (s := 215399808) (p := 69) (r := 2) (by decide) h95 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h97 := split_prime (n := 109627749) (s := 215399808) (p := 67) (r := 2) (by decide) h96 (fun _ => h53)
  have h98 := split_prime (n := 109627749) (s := 215399808) (p := 65) (r := 2) (by decide) h97 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h99 := split_prime (n := 109627749) (s := 215399808) (p := 63) (r := 2) (by decide) h98 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h100 := split_prime (n := 109627749) (s := 215399808) (p := 61) (r := 2) (by decide) h99 (fun _ => h52)
  have h101 := split_prime (n := 109627749) (s := 215399808) (p := 59) (r := 2) (by decide) h100 (fun _ => h51)
  have h102 := split_prime (n := 109627749) (s := 215399808) (p := 57) (r := 2) (by decide) h101 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h103 := split_jump (n := 109627749) (s := 215399808) (p := 33) (B := 55) (r := 2) (by decide) (by decide) h102
  have h104 := power 3536379 6731244 31 2 3 (by decide +kernel)
  have h105 := split_power (n := 3536379) (s := 6731244) (p := 31) (e := 1) (r := 3) h103 h104
  have h106 := power 130846023 255787272 47 1 2 (by decide +kernel)
  have h107 := power 130846023 255787272 53 1 2 (by decide +kernel)
  have h108 := power 130846023 255787272 59 1 2 (by decide +kernel)
  have h109 := power 130846023 255787272 61 1 2 (by decide +kernel)
  have h110 := power 130846023 255787272 67 1 2 (by decide +kernel)
  have h111 := power 130846023 255787272 71 1 2 (by decide +kernel)
  have h112 := scan 130846023 255787272 73 3 (by decide +kernel)
  have h113 := split_prime (n := 130846023) (s := 255787272) (p := 71) (r := 2) (by decide) h112 (fun _ => h111)
  have h114 := split_prime (n := 130846023) (s := 255787272) (p := 69) (r := 2) (by decide) h113 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h115 := split_prime (n := 130846023) (s := 255787272) (p := 67) (r := 2) (by decide) h114 (fun _ => h110)
  have h116 := split_prime (n := 130846023) (s := 255787272) (p := 65) (r := 2) (by decide) h115 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h117 := split_prime (n := 130846023) (s := 255787272) (p := 63) (r := 2) (by decide) h116 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h118 := split_prime (n := 130846023) (s := 255787272) (p := 61) (r := 2) (by decide) h117 (fun _ => h109)
  have h119 := split_prime (n := 130846023) (s := 255787272) (p := 59) (r := 2) (by decide) h118 (fun _ => h108)
  have h120 := split_prime (n := 130846023) (s := 255787272) (p := 57) (r := 2) (by decide) h119 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h121 := split_prime (n := 130846023) (s := 255787272) (p := 55) (r := 2) (by decide) h120 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h122 := split_prime (n := 130846023) (s := 255787272) (p := 53) (r := 2) (by decide) h121 (fun _ => h107)
  have h123 := split_prime (n := 130846023) (s := 255787272) (p := 51) (r := 2) (by decide) h122 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h124 := split_prime (n := 130846023) (s := 255787272) (p := 49) (r := 2) (by decide) h123 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h125 := split_prime (n := 130846023) (s := 255787272) (p := 47) (r := 2) (by decide) h124 (fun _ => h106)
  have h126 := split_prime (n := 130846023) (s := 255787272) (p := 45) (r := 2) (by decide) h125 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h127 := split_jump (n := 130846023) (s := 255787272) (p := 39) (B := 43) (r := 2) (by decide) (by decide) h126
  have h128 := power 3536379 6731244 37 2 3 (by decide +kernel)
  have h129 := split_power (n := 3536379) (s := 6731244) (p := 37) (e := 1) (r := 3) h127 h128
  have h130 := power 3536379 6731244 41 1 3 (by decide +kernel)
  have h131 := power 3536379 6731244 43 1 3 (by decide +kernel)
  have h132 := scan 166209813 323099712 49 3 (by decide +kernel)
  have h133 := power 3536379 6731244 47 2 3 (by decide +kernel)
  have h134 := split_power (n := 3536379) (s := 6731244) (p := 47) (e := 1) (r := 3) h132 h133
  have h135 := power 3536379 6731244 53 1 3 (by decide +kernel)
  have h136 := power 3536379 6731244 59 1 3 (by decide +kernel)
  have h137 := power 3536379 6731244 61 1 3 (by decide +kernel)
  have h138 := scan 3536379 6731244 63 4 (by decide +kernel)
  have h139 := split_prime (n := 3536379) (s := 6731244) (p := 61) (r := 3) (by decide) h138 (fun _ => h137)
  have h140 := split_prime (n := 3536379) (s := 6731244) (p := 59) (r := 3) (by decide) h139 (fun _ => h136)
  have h141 := split_prime (n := 3536379) (s := 6731244) (p := 57) (r := 3) (by decide) h140 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h142 := split_prime (n := 3536379) (s := 6731244) (p := 55) (r := 3) (by decide) h141 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h143 := split_prime (n := 3536379) (s := 6731244) (p := 53) (r := 3) (by decide) h142 (fun _ => h135)
  have h144 := split_prime (n := 3536379) (s := 6731244) (p := 51) (r := 3) (by decide) h143 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h145 := split_prime (n := 3536379) (s := 6731244) (p := 49) (r := 3) (by decide) h144 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h146 := split_prime (n := 3536379) (s := 6731244) (p := 47) (r := 3) (by decide) h145 (fun _ => h134)
  have h147 := split_prime (n := 3536379) (s := 6731244) (p := 45) (r := 3) (by decide) h146 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h148 := split_prime (n := 3536379) (s := 6731244) (p := 43) (r := 3) (by decide) h147 (fun _ => h131)
  have h149 := split_prime (n := 3536379) (s := 6731244) (p := 41) (r := 3) (by decide) h148 (fun _ => h130)
  have h150 := split_prime (n := 3536379) (s := 6731244) (p := 39) (r := 3) (by decide) h149 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h151 := split_prime (n := 3536379) (s := 6731244) (p := 37) (r := 3) (by decide) h150 (fun _ => h129)
  have h152 := split_prime (n := 3536379) (s := 6731244) (p := 35) (r := 3) (by decide) h151 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h153 := split_prime (n := 3536379) (s := 6731244) (p := 33) (r := 3) (by decide) h152 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h154 := split_prime (n := 3536379) (s := 6731244) (p := 31) (r := 3) (by decide) h153 (fun _ => h105)
  have h155 := split_prime (n := 3536379) (s := 6731244) (p := 29) (r := 3) (by decide) h154 (fun _ => h50)
  have h156 := split_prime (n := 3536379) (s := 6731244) (p := 27) (r := 3) (by decide) h155 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h157 := split_prime (n := 3536379) (s := 6731244) (p := 25) (r := 3) (by decide) h156 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h158 := split_prime (n := 3536379) (s := 6731244) (p := 23) (r := 3) (by decide) h157 (fun _ => h1)
  have h159 := split_prime (n := 3536379) (s := 6731244) (p := 21) (r := 3) (by decide) h158 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h160 := split_jump (n := 3536379) (s := 6731244) (p := 13) (B := 19) (r := 3) (by decide) (by decide) h159
  have h161 := power 38900169 74604621 29 1 3 (by decide +kernel)
  have h162 := power 38900169 74604621 31 1 3 (by decide +kernel)
  have h163 := power 38900169 74604621 37 1 3 (by decide +kernel)
  have h164 := power 38900169 74604621 41 1 3 (by decide +kernel)
  have h165 := power 38900169 74604621 43 1 3 (by decide +kernel)
  have h166 := power 38900169 74604621 47 1 3 (by decide +kernel)
  have h167 := scan 38900169 74604621 49 4 (by decide +kernel)
  have h168 := split_prime (n := 38900169) (s := 74604621) (p := 47) (r := 3) (by decide) h167 (fun _ => h166)
  have h169 := split_prime (n := 38900169) (s := 74604621) (p := 45) (r := 3) (by decide) h168 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h170 := split_prime (n := 38900169) (s := 74604621) (p := 43) (r := 3) (by decide) h169 (fun _ => h165)
  have h171 := split_prime (n := 38900169) (s := 74604621) (p := 41) (r := 3) (by decide) h170 (fun _ => h164)
  have h172 := split_prime (n := 38900169) (s := 74604621) (p := 39) (r := 3) (by decide) h171 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h173 := split_prime (n := 38900169) (s := 74604621) (p := 37) (r := 3) (by decide) h172 (fun _ => h163)
  have h174 := split_prime (n := 38900169) (s := 74604621) (p := 35) (r := 3) (by decide) h173 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h175 := split_prime (n := 38900169) (s := 74604621) (p := 33) (r := 3) (by decide) h174 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h176 := split_prime (n := 38900169) (s := 74604621) (p := 31) (r := 3) (by decide) h175 (fun _ => h162)
  have h177 := split_prime (n := 38900169) (s := 74604621) (p := 29) (r := 3) (by decide) h176 (fun _ => h161)
  have h178 := split_prime (n := 38900169) (s := 74604621) (p := 27) (r := 3) (by decide) h177 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h179 := split_prime (n := 38900169) (s := 74604621) (p := 25) (r := 3) (by decide) h178 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h180 := split_jump (n := 38900169) (s := 74604621) (p := 13) (B := 23) (r := 3) (by decide) (by decide) h179
  have h181 := power 321489 560937 11 3 4 (by decide +kernel)
  have h182 := split_power (n := 321489) (s := 560937) (p := 11) (e := 2) (r := 4) h180 h181
  have h183 := split_power (n := 321489) (s := 560937) (p := 11) (e := 1) (r := 4) h160 h182
  have h184 := power 321489 560937 13 1 4 (by decide +kernel)
  have h185 := power 5465313 10096866 19 1 3 (by decide +kernel)
  have h186 := power 5465313 10096866 23 1 3 (by decide +kernel)
  have h187 := power 5465313 10096866 29 1 3 (by decide +kernel)
  have h188 := scan 5465313 10096866 31 4 (by decide +kernel)
  have h189 := split_prime (n := 5465313) (s := 10096866) (p := 29) (r := 3) (by decide) h188 (fun _ => h187)
  have h190 := split_prime (n := 5465313) (s := 10096866) (p := 27) (r := 3) (by decide) h189 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h191 := split_prime (n := 5465313) (s := 10096866) (p := 25) (r := 3) (by decide) h190 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h192 := split_prime (n := 5465313) (s := 10096866) (p := 23) (r := 3) (by decide) h191 (fun _ => h186)
  have h193 := split_prime (n := 5465313) (s := 10096866) (p := 21) (r := 3) (by decide) h192 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h194 := split_prime (n := 5465313) (s := 10096866) (p := 19) (r := 3) (by decide) h193 (fun _ => h185)
  have h195 := power 92910321 172207659 19 1 3 (by decide +kernel)
  have h196 := power 92910321 172207659 23 1 3 (by decide +kernel)
  have h197 := power 92910321 172207659 29 1 3 (by decide +kernel)
  have h198 := scan 92910321 172207659 31 4 (by decide +kernel)
  have h199 := split_prime (n := 92910321) (s := 172207659) (p := 29) (r := 3) (by decide) h198 (fun _ => h197)
  have h200 := split_prime (n := 92910321) (s := 172207659) (p := 27) (r := 3) (by decide) h199 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h201 := split_prime (n := 92910321) (s := 172207659) (p := 25) (r := 3) (by decide) h200 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h202 := split_prime (n := 92910321) (s := 172207659) (p := 23) (r := 3) (by decide) h201 (fun _ => h196)
  have h203 := split_prime (n := 92910321) (s := 172207659) (p := 21) (r := 3) (by decide) h202 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h204 := split_prime (n := 92910321) (s := 172207659) (p := 19) (r := 3) (by decide) h203 (fun _ => h195)
  have h205 := power 321489 560937 17 3 4 (by decide +kernel)
  have h206 := split_power (n := 321489) (s := 560937) (p := 17) (e := 2) (r := 4) h204 h205
  have h207 := split_power (n := 321489) (s := 560937) (p := 17) (e := 1) (r := 4) h194 h206
  have h208 := power 321489 560937 19 1 4 (by decide +kernel)
  have h209 := scan 7394247 13462488 25 4 (by decide +kernel)
  have h210 := power 321489 560937 23 2 4 (by decide +kernel)
  have h211 := split_power (n := 321489) (s := 560937) (p := 23) (e := 1) (r := 4) h209 h210
  have h212 := scan 321489 560937 25 5 (by decide +kernel)
  have h213 := split_prime (n := 321489) (s := 560937) (p := 23) (r := 4) (by decide) h212 (fun _ => h211)
  have h214 := split_prime (n := 321489) (s := 560937) (p := 21) (r := 4) (by decide) h213 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h215 := split_prime (n := 321489) (s := 560937) (p := 19) (r := 4) (by decide) h214 (fun _ => h208)
  have h216 := split_prime (n := 321489) (s := 560937) (p := 17) (r := 4) (by decide) h215 (fun _ => h207)
  have h217 := split_prime (n := 321489) (s := 560937) (p := 15) (r := 4) (by decide) h216 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h218 := split_prime (n := 321489) (s := 560937) (p := 13) (r := 4) (by decide) h217 (fun _ => h184)
  have h219 := split_prime (n := 321489) (s := 560937) (p := 11) (r := 4) (by decide) h218 (fun _ => h183)
  have h220 := split_prime (n := 321489) (s := 560937) (p := 9) (r := 4) (by decide) h219 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h221 := power 24754653 47236800 23 1 3 (by decide +kernel)
  have h222 := power 24754653 47236800 29 1 3 (by decide +kernel)
  have h223 := power 767394243 1511577600 67 1 2 (by decide +kernel)
  have h224 := power 767394243 1511577600 71 1 2 (by decide +kernel)
  have h225 := power 767394243 1511577600 73 1 2 (by decide +kernel)
  have h226 := power 767394243 1511577600 79 1 2 (by decide +kernel)
  have h227 := power 767394243 1511577600 83 1 2 (by decide +kernel)
  have h228 := power 767394243 1511577600 89 1 2 (by decide +kernel)
  have h229 := power 767394243 1511577600 97 1 2 (by decide +kernel)
  have h230 := power 767394243 1511577600 101 1 2 (by decide +kernel)
  have h231 := scan 767394243 1511577600 103 3 (by decide +kernel)
  have h232 := split_prime (n := 767394243) (s := 1511577600) (p := 101) (r := 2) (by decide) h231 (fun _ => h230)
  have h233 := split_prime (n := 767394243) (s := 1511577600) (p := 99) (r := 2) (by decide) h232 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h234 := split_prime (n := 767394243) (s := 1511577600) (p := 97) (r := 2) (by decide) h233 (fun _ => h229)
  have h235 := split_prime (n := 767394243) (s := 1511577600) (p := 95) (r := 2) (by decide) h234 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h236 := split_prime (n := 767394243) (s := 1511577600) (p := 93) (r := 2) (by decide) h235 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h237 := split_prime (n := 767394243) (s := 1511577600) (p := 91) (r := 2) (by decide) h236 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h238 := split_prime (n := 767394243) (s := 1511577600) (p := 89) (r := 2) (by decide) h237 (fun _ => h228)
  have h239 := split_prime (n := 767394243) (s := 1511577600) (p := 87) (r := 2) (by decide) h238 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h240 := split_prime (n := 767394243) (s := 1511577600) (p := 85) (r := 2) (by decide) h239 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h241 := split_prime (n := 767394243) (s := 1511577600) (p := 83) (r := 2) (by decide) h240 (fun _ => h227)
  have h242 := split_prime (n := 767394243) (s := 1511577600) (p := 81) (r := 2) (by decide) h241 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h243 := split_prime (n := 767394243) (s := 1511577600) (p := 79) (r := 2) (by decide) h242 (fun _ => h226)
  have h244 := split_prime (n := 767394243) (s := 1511577600) (p := 77) (r := 2) (by decide) h243 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h245 := split_prime (n := 767394243) (s := 1511577600) (p := 75) (r := 2) (by decide) h244 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h246 := split_prime (n := 767394243) (s := 1511577600) (p := 73) (r := 2) (by decide) h245 (fun _ => h225)
  have h247 := split_prime (n := 767394243) (s := 1511577600) (p := 71) (r := 2) (by decide) h246 (fun _ => h224)
  have h248 := split_prime (n := 767394243) (s := 1511577600) (p := 69) (r := 2) (by decide) h247 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h249 := split_prime (n := 767394243) (s := 1511577600) (p := 67) (r := 2) (by decide) h248 (fun _ => h223)
  have h250 := split_jump (n := 767394243) (s := 1511577600) (p := 33) (B := 65) (r := 2) (by decide) (by decide) h249
  have h251 := power 24754653 47236800 31 2 3 (by decide +kernel)
  have h252 := split_power (n := 24754653) (s := 47236800) (p := 31) (e := 1) (r := 3) h250 h251
  have h253 := power 915922161 1794998400 53 1 2 (by decide +kernel)
  have h254 := power 915922161 1794998400 59 1 2 (by decide +kernel)
  have h255 := power 915922161 1794998400 61 1 2 (by decide +kernel)
  have h256 := power 915922161 1794998400 67 1 2 (by decide +kernel)
  have h257 := power 915922161 1794998400 71 1 2 (by decide +kernel)
  have h258 := power 915922161 1794998400 73 1 2 (by decide +kernel)
  have h259 := power 915922161 1794998400 79 1 2 (by decide +kernel)
  have h260 := power 915922161 1794998400 83 1 2 (by decide +kernel)
  have h261 := power 915922161 1794998400 89 1 2 (by decide +kernel)
  have h262 := power 915922161 1794998400 97 1 2 (by decide +kernel)
  have h263 := power 915922161 1794998400 101 1 2 (by decide +kernel)
  have h264 := power 915922161 1794998400 103 1 2 (by decide +kernel)
  have h265 := scan 915922161 1794998400 105 3 (by decide +kernel)
  have h266 := split_prime (n := 915922161) (s := 1794998400) (p := 103) (r := 2) (by decide) h265 (fun _ => h264)
  have h267 := split_prime (n := 915922161) (s := 1794998400) (p := 101) (r := 2) (by decide) h266 (fun _ => h263)
  have h268 := split_prime (n := 915922161) (s := 1794998400) (p := 99) (r := 2) (by decide) h267 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h269 := split_prime (n := 915922161) (s := 1794998400) (p := 97) (r := 2) (by decide) h268 (fun _ => h262)
  have h270 := split_prime (n := 915922161) (s := 1794998400) (p := 95) (r := 2) (by decide) h269 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h271 := split_prime (n := 915922161) (s := 1794998400) (p := 93) (r := 2) (by decide) h270 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h272 := split_prime (n := 915922161) (s := 1794998400) (p := 91) (r := 2) (by decide) h271 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h273 := split_prime (n := 915922161) (s := 1794998400) (p := 89) (r := 2) (by decide) h272 (fun _ => h261)
  have h274 := split_prime (n := 915922161) (s := 1794998400) (p := 87) (r := 2) (by decide) h273 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h275 := split_prime (n := 915922161) (s := 1794998400) (p := 85) (r := 2) (by decide) h274 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h276 := split_prime (n := 915922161) (s := 1794998400) (p := 83) (r := 2) (by decide) h275 (fun _ => h260)
  have h277 := split_prime (n := 915922161) (s := 1794998400) (p := 81) (r := 2) (by decide) h276 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h278 := split_prime (n := 915922161) (s := 1794998400) (p := 79) (r := 2) (by decide) h277 (fun _ => h259)
  have h279 := split_prime (n := 915922161) (s := 1794998400) (p := 77) (r := 2) (by decide) h278 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h280 := split_prime (n := 915922161) (s := 1794998400) (p := 75) (r := 2) (by decide) h279 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h281 := split_prime (n := 915922161) (s := 1794998400) (p := 73) (r := 2) (by decide) h280 (fun _ => h258)
  have h282 := split_prime (n := 915922161) (s := 1794998400) (p := 71) (r := 2) (by decide) h281 (fun _ => h257)
  have h283 := split_prime (n := 915922161) (s := 1794998400) (p := 69) (r := 2) (by decide) h282 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h284 := split_prime (n := 915922161) (s := 1794998400) (p := 67) (r := 2) (by decide) h283 (fun _ => h256)
  have h285 := split_prime (n := 915922161) (s := 1794998400) (p := 65) (r := 2) (by decide) h284 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h286 := split_prime (n := 915922161) (s := 1794998400) (p := 63) (r := 2) (by decide) h285 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h287 := split_prime (n := 915922161) (s := 1794998400) (p := 61) (r := 2) (by decide) h286 (fun _ => h255)
  have h288 := split_prime (n := 915922161) (s := 1794998400) (p := 59) (r := 2) (by decide) h287 (fun _ => h254)
  have h289 := split_prime (n := 915922161) (s := 1794998400) (p := 57) (r := 2) (by decide) h288 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h290 := split_prime (n := 915922161) (s := 1794998400) (p := 55) (r := 2) (by decide) h289 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h291 := split_prime (n := 915922161) (s := 1794998400) (p := 53) (r := 2) (by decide) h290 (fun _ => h253)
  have h292 := split_prime (n := 915922161) (s := 1794998400) (p := 51) (r := 2) (by decide) h291 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h293 := split_prime (n := 915922161) (s := 1794998400) (p := 49) (r := 2) (by decide) h292 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h294 := split_jump (n := 915922161) (s := 1794998400) (p := 39) (B := 47) (r := 2) (by decide) (by decide) h293
  have h295 := power 24754653 47236800 37 2 3 (by decide +kernel)
  have h296 := split_power (n := 24754653) (s := 47236800) (p := 37) (e := 1) (r := 3) h294 h295
  have h297 := power 24754653 47236800 41 1 3 (by decide +kernel)
  have h298 := power 24754653 47236800 43 1 3 (by decide +kernel)
  have h299 := power 1163468691 2267366400 53 1 2 (by decide +kernel)
  have h300 := power 1163468691 2267366400 59 1 2 (by decide +kernel)
  have h301 := scan 1163468691 2267366400 61 3 (by decide +kernel)
  have h302 := split_prime (n := 1163468691) (s := 2267366400) (p := 59) (r := 2) (by decide) h301 (fun _ => h300)
  have h303 := split_prime (n := 1163468691) (s := 2267366400) (p := 57) (r := 2) (by decide) h302 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h304 := split_prime (n := 1163468691) (s := 2267366400) (p := 55) (r := 2) (by decide) h303 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h305 := split_prime (n := 1163468691) (s := 2267366400) (p := 53) (r := 2) (by decide) h304 (fun _ => h299)
  have h306 := split_prime (n := 1163468691) (s := 2267366400) (p := 51) (r := 2) (by decide) h305 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h307 := split_prime (n := 1163468691) (s := 2267366400) (p := 49) (r := 2) (by decide) h306 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h308 := power 24754653 47236800 47 2 3 (by decide +kernel)
  have h309 := split_power (n := 24754653) (s := 47236800) (p := 47) (e := 1) (r := 3) h307 h308
  have h310 := power 24754653 47236800 53 1 3 (by decide +kernel)
  have h311 := power 24754653 47236800 59 1 3 (by decide +kernel)
  have h312 := scan 24754653 47236800 61 4 (by decide +kernel)
  have h313 := split_prime (n := 24754653) (s := 47236800) (p := 59) (r := 3) (by decide) h312 (fun _ => h311)
  have h314 := split_prime (n := 24754653) (s := 47236800) (p := 57) (r := 3) (by decide) h313 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h315 := split_prime (n := 24754653) (s := 47236800) (p := 55) (r := 3) (by decide) h314 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h316 := split_prime (n := 24754653) (s := 47236800) (p := 53) (r := 3) (by decide) h315 (fun _ => h310)
  have h317 := split_prime (n := 24754653) (s := 47236800) (p := 51) (r := 3) (by decide) h316 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h318 := split_prime (n := 24754653) (s := 47236800) (p := 49) (r := 3) (by decide) h317 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h319 := split_prime (n := 24754653) (s := 47236800) (p := 47) (r := 3) (by decide) h318 (fun _ => h309)
  have h320 := split_prime (n := 24754653) (s := 47236800) (p := 45) (r := 3) (by decide) h319 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h321 := split_prime (n := 24754653) (s := 47236800) (p := 43) (r := 3) (by decide) h320 (fun _ => h298)
  have h322 := split_prime (n := 24754653) (s := 47236800) (p := 41) (r := 3) (by decide) h321 (fun _ => h297)
  have h323 := split_prime (n := 24754653) (s := 47236800) (p := 39) (r := 3) (by decide) h322 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h324 := split_prime (n := 24754653) (s := 47236800) (p := 37) (r := 3) (by decide) h323 (fun _ => h296)
  have h325 := split_prime (n := 24754653) (s := 47236800) (p := 35) (r := 3) (by decide) h324 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h326 := split_prime (n := 24754653) (s := 47236800) (p := 33) (r := 3) (by decide) h325 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h327 := split_prime (n := 24754653) (s := 47236800) (p := 31) (r := 3) (by decide) h326 (fun _ => h252)
  have h328 := split_prime (n := 24754653) (s := 47236800) (p := 29) (r := 3) (by decide) h327 (fun _ => h222)
  have h329 := split_prime (n := 24754653) (s := 47236800) (p := 27) (r := 3) (by decide) h328 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h330 := split_prime (n := 24754653) (s := 47236800) (p := 25) (r := 3) (by decide) h329 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h331 := split_prime (n := 24754653) (s := 47236800) (p := 23) (r := 3) (by decide) h330 (fun _ => h221)
  have h332 := split_prime (n := 24754653) (s := 47236800) (p := 21) (r := 3) (by decide) h331 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h333 := split_jump (n := 24754653) (s := 47236800) (p := 13) (B := 19) (r := 3) (by decide) (by decide) h332
  have h334 := power 2250423 3936400 11 2 4 (by decide +kernel)
  have h335 := split_power (n := 2250423) (s := 3936400) (p := 11) (e := 1) (r := 4) h333 h334
  have h336 := scan 29255499 55109600 15 4 (by decide +kernel)
  have h337 := power 2250423 3936400 13 2 4 (by decide +kernel)
  have h338 := split_power (n := 2250423) (s := 3936400) (p := 13) (e := 1) (r := 4) h336 h337
  have h339 := power 726886629 1417104000 41 1 2 (by decide +kernel)
  have h340 := power 726886629 1417104000 43 1 2 (by decide +kernel)
  have h341 := power 726886629 1417104000 47 1 2 (by decide +kernel)
  have h342 := power 726886629 1417104000 53 1 2 (by decide +kernel)
  have h343 := power 726886629 1417104000 59 1 2 (by decide +kernel)
  have h344 := scan 726886629 1417104000 61 3 (by decide +kernel)
  have h345 := split_prime (n := 726886629) (s := 1417104000) (p := 59) (r := 2) (by decide) h344 (fun _ => h343)
  have h346 := split_prime (n := 726886629) (s := 1417104000) (p := 57) (r := 2) (by decide) h345 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h347 := split_prime (n := 726886629) (s := 1417104000) (p := 55) (r := 2) (by decide) h346 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h348 := split_prime (n := 726886629) (s := 1417104000) (p := 53) (r := 2) (by decide) h347 (fun _ => h342)
  have h349 := split_prime (n := 726886629) (s := 1417104000) (p := 51) (r := 2) (by decide) h348 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h350 := split_prime (n := 726886629) (s := 1417104000) (p := 49) (r := 2) (by decide) h349 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h351 := split_prime (n := 726886629) (s := 1417104000) (p := 47) (r := 2) (by decide) h350 (fun _ => h341)
  have h352 := split_prime (n := 726886629) (s := 1417104000) (p := 45) (r := 2) (by decide) h351 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h353 := split_prime (n := 726886629) (s := 1417104000) (p := 43) (r := 2) (by decide) h352 (fun _ => h340)
  have h354 := split_prime (n := 726886629) (s := 1417104000) (p := 41) (r := 2) (by decide) h353 (fun _ => h339)
  have h355 := split_prime (n := 726886629) (s := 1417104000) (p := 39) (r := 2) (by decide) h354 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h356 := split_jump (n := 726886629) (s := 1417104000) (p := 21) (B := 37) (r := 2) (by decide) (by decide) h355
  have h357 := power 38257191 70855200 19 2 3 (by decide +kernel)
  have h358 := split_power (n := 38257191) (s := 70855200) (p := 19) (e := 1) (r := 3) h356 h357
  have h359 := power 38257191 70855200 23 1 3 (by decide +kernel)
  have h360 := power 38257191 70855200 29 1 3 (by decide +kernel)
  have h361 := scan 38257191 70855200 31 4 (by decide +kernel)
  have h362 := split_prime (n := 38257191) (s := 70855200) (p := 29) (r := 3) (by decide) h361 (fun _ => h360)
  have h363 := split_prime (n := 38257191) (s := 70855200) (p := 27) (r := 3) (by decide) h362 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h364 := split_prime (n := 38257191) (s := 70855200) (p := 25) (r := 3) (by decide) h363 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h365 := split_prime (n := 38257191) (s := 70855200) (p := 23) (r := 3) (by decide) h364 (fun _ => h359)
  have h366 := split_prime (n := 38257191) (s := 70855200) (p := 21) (r := 3) (by decide) h365 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h367 := split_prime (n := 38257191) (s := 70855200) (p := 19) (r := 3) (by decide) h366 (fun _ => h358)
  have h368 := power 650372247 1208474800 19 1 3 (by decide +kernel)
  have h369 := power 650372247 1208474800 23 1 3 (by decide +kernel)
  have h370 := power 650372247 1208474800 29 1 3 (by decide +kernel)
  have h371 := scan 650372247 1208474800 31 4 (by decide +kernel)
  have h372 := split_prime (n := 650372247) (s := 1208474800) (p := 29) (r := 3) (by decide) h371 (fun _ => h370)
  have h373 := split_prime (n := 650372247) (s := 1208474800) (p := 27) (r := 3) (by decide) h372 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h374 := split_prime (n := 650372247) (s := 1208474800) (p := 25) (r := 3) (by decide) h373 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h375 := split_prime (n := 650372247) (s := 1208474800) (p := 23) (r := 3) (by decide) h374 (fun _ => h369)
  have h376 := split_prime (n := 650372247) (s := 1208474800) (p := 21) (r := 3) (by decide) h375 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h377 := split_prime (n := 650372247) (s := 1208474800) (p := 19) (r := 3) (by decide) h376 (fun _ => h368)
  have h378 := power 2250423 3936400 17 3 4 (by decide +kernel)
  have h379 := split_power (n := 2250423) (s := 3936400) (p := 17) (e := 2) (r := 4) h377 h378
  have h380 := split_power (n := 2250423) (s := 3936400) (p := 17) (e := 1) (r := 4) h367 h379
  have h381 := power 983434851 1889472000 29 1 2 (by decide +kernel)
  have h382 := power 983434851 1889472000 31 1 2 (by decide +kernel)
  have h383 := scan 983434851 1889472000 33 3 (by decide +kernel)
  have h384 := split_prime (n := 983434851) (s := 1889472000) (p := 31) (r := 2) (by decide) h383 (fun _ => h382)
  have h385 := split_prime (n := 983434851) (s := 1889472000) (p := 29) (r := 2) (by decide) h384 (fun _ => h381)
  have h386 := split_prime (n := 983434851) (s := 1889472000) (p := 27) (r := 2) (by decide) h385 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h387 := split_prime (n := 983434851) (s := 1889472000) (p := 25) (r := 2) (by decide) h386 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h388 := power 42758037 78728000 23 2 3 (by decide +kernel)
  have h389 := split_power (n := 42758037) (s := 78728000) (p := 23) (e := 1) (r := 3) h387 h388
  have h390 := power 42758037 78728000 29 1 3 (by decide +kernel)
  have h391 := scan 42758037 78728000 31 4 (by decide +kernel)
  have h392 := split_prime (n := 42758037) (s := 78728000) (p := 29) (r := 3) (by decide) h391 (fun _ => h390)
  have h393 := split_prime (n := 42758037) (s := 78728000) (p := 27) (r := 3) (by decide) h392 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h394 := split_prime (n := 42758037) (s := 78728000) (p := 25) (r := 3) (by decide) h393 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h395 := split_prime (n := 42758037) (s := 78728000) (p := 23) (r := 3) (by decide) h394 (fun _ => h389)
  have h396 := split_prime (n := 42758037) (s := 78728000) (p := 21) (r := 3) (by decide) h395 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h397 := power 2250423 3936400 19 2 4 (by decide +kernel)
  have h398 := split_power (n := 2250423) (s := 3936400) (p := 19) (e := 1) (r := 4) h396 h397
  have h399 := scan 51759729 94473600 25 4 (by decide +kernel)
  have h400 := power 2250423 3936400 23 2 4 (by decide +kernel)
  have h401 := split_power (n := 2250423) (s := 3936400) (p := 23) (e := 1) (r := 4) h399 h400
  have h402 := scan 2250423 3936400 25 5 (by decide +kernel)
  have h403 := split_prime (n := 2250423) (s := 3936400) (p := 23) (r := 4) (by decide) h402 (fun _ => h401)
  have h404 := split_prime (n := 2250423) (s := 3936400) (p := 21) (r := 4) (by decide) h403 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h405 := split_prime (n := 2250423) (s := 3936400) (p := 19) (r := 4) (by decide) h404 (fun _ => h398)
  have h406 := split_prime (n := 2250423) (s := 3936400) (p := 17) (r := 4) (by decide) h405 (fun _ => h380)
  have h407 := split_prime (n := 2250423) (s := 3936400) (p := 15) (r := 4) (by decide) h406 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h408 := split_prime (n := 2250423) (s := 3936400) (p := 13) (r := 4) (by decide) h407 (fun _ => h338)
  have h409 := split_prime (n := 2250423) (s := 3936400) (p := 11) (r := 4) (by decide) h408 (fun _ => h335)
  have h410 := split_prime (n := 2250423) (s := 3936400) (p := 9) (r := 4) (by decide) h409 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h411 := power 173282571 330775692 23 1 3 (by decide +kernel)
  have h412 := power 173282571 330775692 29 1 3 (by decide +kernel)
  have h413 := power 173282571 330775692 31 1 3 (by decide +kernel)
  have h414 := power 173282571 330775692 37 1 3 (by decide +kernel)
  have h415 := power 173282571 330775692 41 1 3 (by decide +kernel)
  have h416 := power 173282571 330775692 43 1 3 (by decide +kernel)
  have h417 := power 173282571 330775692 47 1 3 (by decide +kernel)
  have h418 := power 173282571 330775692 53 1 3 (by decide +kernel)
  have h419 := power 173282571 330775692 59 1 3 (by decide +kernel)
  have h420 := scan 173282571 330775692 61 4 (by decide +kernel)
  have h421 := split_prime (n := 173282571) (s := 330775692) (p := 59) (r := 3) (by decide) h420 (fun _ => h419)
  have h422 := split_prime (n := 173282571) (s := 330775692) (p := 57) (r := 3) (by decide) h421 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h423 := split_prime (n := 173282571) (s := 330775692) (p := 55) (r := 3) (by decide) h422 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h424 := split_prime (n := 173282571) (s := 330775692) (p := 53) (r := 3) (by decide) h423 (fun _ => h418)
  have h425 := split_prime (n := 173282571) (s := 330775692) (p := 51) (r := 3) (by decide) h424 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h426 := split_prime (n := 173282571) (s := 330775692) (p := 49) (r := 3) (by decide) h425 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h427 := split_prime (n := 173282571) (s := 330775692) (p := 47) (r := 3) (by decide) h426 (fun _ => h417)
  have h428 := split_prime (n := 173282571) (s := 330775692) (p := 45) (r := 3) (by decide) h427 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h429 := split_prime (n := 173282571) (s := 330775692) (p := 43) (r := 3) (by decide) h428 (fun _ => h416)
  have h430 := split_prime (n := 173282571) (s := 330775692) (p := 41) (r := 3) (by decide) h429 (fun _ => h415)
  have h431 := split_prime (n := 173282571) (s := 330775692) (p := 39) (r := 3) (by decide) h430 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h432 := split_prime (n := 173282571) (s := 330775692) (p := 37) (r := 3) (by decide) h431 (fun _ => h414)
  have h433 := split_prime (n := 173282571) (s := 330775692) (p := 35) (r := 3) (by decide) h432 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h434 := split_prime (n := 173282571) (s := 330775692) (p := 33) (r := 3) (by decide) h433 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h435 := split_prime (n := 173282571) (s := 330775692) (p := 31) (r := 3) (by decide) h434 (fun _ => h413)
  have h436 := split_prime (n := 173282571) (s := 330775692) (p := 29) (r := 3) (by decide) h435 (fun _ => h412)
  have h437 := split_prime (n := 173282571) (s := 330775692) (p := 27) (r := 3) (by decide) h436 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h438 := split_prime (n := 173282571) (s := 330775692) (p := 25) (r := 3) (by decide) h437 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h439 := split_prime (n := 173282571) (s := 330775692) (p := 23) (r := 3) (by decide) h438 (fun _ => h411)
  have h440 := split_prime (n := 173282571) (s := 330775692) (p := 21) (r := 3) (by decide) h439 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h441 := split_jump (n := 173282571) (s := 330775692) (p := 13) (B := 19) (r := 3) (by decide) (by decide) h440
  have h442 := power 15752961 27564641 11 2 4 (by decide +kernel)
  have h443 := split_power (n := 15752961) (s := 27564641) (p := 11) (e := 1) (r := 4) h441 h442
  have h444 := power 15752961 27564641 13 1 4 (by decide +kernel)
  have h445 := power 267800337 496163538 19 1 3 (by decide +kernel)
  have h446 := scan 267800337 496163538 21 4 (by decide +kernel)
  have h447 := split_prime (n := 267800337) (s := 496163538) (p := 19) (r := 3) (by decide) h446 (fun _ => h445)
  have h448 := power 15752961 27564641 17 2 4 (by decide +kernel)
  have h449 := split_power (n := 15752961) (s := 27564641) (p := 17) (e := 1) (r := 4) h447 h448
  have h450 := power 299306259 551292820 23 1 3 (by decide +kernel)
  have h451 := scan 299306259 551292820 25 4 (by decide +kernel)
  have h452 := split_prime (n := 299306259) (s := 551292820) (p := 23) (r := 3) (by decide) h451 (fun _ => h450)
  have h453 := split_prime (n := 299306259) (s := 551292820) (p := 21) (r := 3) (by decide) h452 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h454 := power 15752961 27564641 19 2 4 (by decide +kernel)
  have h455 := split_power (n := 15752961) (s := 27564641) (p := 19) (e := 1) (r := 4) h453 h454
  have h456 := scan 15752961 27564641 21 5 (by decide +kernel)
  have h457 := split_prime (n := 15752961) (s := 27564641) (p := 19) (r := 4) (by decide) h456 (fun _ => h455)
  have h458 := split_prime (n := 15752961) (s := 27564641) (p := 17) (r := 4) (by decide) h457 (fun _ => h449)
  have h459 := split_prime (n := 15752961) (s := 27564641) (p := 15) (r := 4) (by decide) h458 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h460 := split_prime (n := 15752961) (s := 27564641) (p := 13) (r := 4) (by decide) h459 (fun _ => h444)
  have h461 := split_prime (n := 15752961) (s := 27564641) (p := 11) (r := 4) (by decide) h460 (fun _ => h443)
  have h462 := split_prime (n := 15752961) (s := 27564641) (p := 9) (r := 4) (by decide) h461 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h463 := power 6561 9841 7 5 5 (by decide +kernel)
  have h464 := split_power (n := 6561) (s := 9841) (p := 7) (e := 4) (r := 5) h462 h463
  have h465 := split_power (n := 6561) (s := 9841) (p := 7) (e := 3) (r := 5) h410 h464
  have h466 := split_power (n := 6561) (s := 9841) (p := 7) (e := 2) (r := 5) h220 h465
  exact h466

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd many count deficiency primeEq positive small
  apply noFiveTinyImpossible (allowed := fun n => n = 8) _ (by omega) noFive base prime coprime largest
    (by omega) odd many count deficiency primeEq bound positive small
  intro r _ _ hr
  have eq : r = 6 := by omega
  rw [value, eq]
  exact split_prime (n := 6561) (s := 9841) (p := 7) (r := 5) (by decide) withoutSeven
    (fun _ => split_power (n := 6561) (s := 9841) (p := 7) (e := 1) (r := 5)
      singleSeven multipleSevens)
