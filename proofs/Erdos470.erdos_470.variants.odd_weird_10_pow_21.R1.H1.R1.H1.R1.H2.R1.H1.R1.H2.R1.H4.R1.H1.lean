import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib

-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H3.lean
-- Adapted the coordinate and divisor-interval lemmas of @tic-top with Claude Code (#275734).
-- Use a base of 3 · 5² · 7, lift first through existing prime factors, then
-- through the three remaining powers in b. The excess must be 2 modulo 4.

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

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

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

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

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

def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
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

def divisorsFromCoordinates : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs =>
    let ds := divisorsFromCoordinates fs
    (List.range (e + 1)).flatMap (fun i => ds.map (fun d => d * p ^ i))

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | fuel + 1, ds =>
    if ds.length < 2 then ds
    else
      let mid := ds.length / 2
      mergeDivisors ds.length (sortDivisors fuel (ds.take mid)) (sortDivisors fuel (ds.drop mid))

def sortedDivisors (fs : Coordinates) : List ℕ :=
  sortDivisors 30 (divisorsFromCoordinates fs)

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []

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

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range (C + 1 - G)).all (fun j =>
    (List.range G).any (fun i => bits.testBit (j + i)))

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨i, hi, hbit⟩ := h j (by omega)
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hbit⟩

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

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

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

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega
theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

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

private theorem oddPrimesBelowThirtyThree {p : ℕ} (hp : p.Prime) (hlt : p < 33)
    (h2 : p ≠ 2) :
    p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
  have checked : ∀ i : Fin 33, i.val.Prime → i.val ≠ 2 →
      i.val ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide
  exact checked ⟨p, hlt⟩ hp h2

theorem fangSupportPrefix_of_divisibility {n next : ℕ} {ps : List ℕ}
    (ho : Odd n) (hnext : next ≤ 33)
    (hvalid : ps.all (fun p => decide (p.Prime ∧ 3 ≤ p ∧ p < next)) = true)
    (hdiv : ∀ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ),
      p < next → (p ∣ n ↔ p ∈ ps)) :
    n.primeFactors.filter (· < next) = ps.toFinset := by
  ext p
  rw [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hmem, hlt⟩
    have hp := Nat.prime_of_mem_primeFactors hmem
    have hd := Nat.dvd_of_mem_primeFactors hmem
    have h2' : p ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ hd)
    exact (hdiv p (oddPrimesBelowThirtyThree hp (hlt.trans_le hnext) h2') hlt).mp hd
  · intro hmem
    obtain ⟨hp, h3, hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hvalid p hmem)
    have hp' := oddPrimesBelowThirtyThree hp (hlt.trans_le hnext) (by omega)
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, (hdiv p hp' hlt).mpr hmem, ho.pos.ne'⟩, hlt⟩

end OddWeirdSubproblems

/- For b = 3 · 5² · 7ᵃ · pᵈ · rᶜ · tᶠ, record bounds on the three
   free primes and rule out the excesses missed by the divisor sums.
   Adapted the prefix bounds of Maurizio Parton with Codex (building on
   #15985) and the bitmap evaluator of @eljot1994 with Claude Code (#357250).
   Unlike the repeated-prime search, the final prime occurs just once. -/
namespace SevenSearch
open OddWeirdSubproblems Finset
theorem powerSum_ge_pow (p e : ℕ) : p^e ≤ powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum]; omega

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

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if primeTest p then p else advance fuel (p+1)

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
        exact composite ((primeTest_true p).mpr prime)
      exact ih (by omega)

private theorem weaken {p q : ℕ} {xs : Coordinates} (bound : p ≤ q) (fit : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    rcases x with ⟨r,e⟩
    exact ⟨bound.trans fit.1,fit.2⟩

-- For large trial primes the consecutive-integer bound suffices.
private def steps (p : ℕ) := if p < 1024 then 32 else 0

private def minimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance (steps p) p; q*minimum (q+1) r

private theorem minimum_le {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) :
    minimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [minimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,positive,rest⟩ := fit
    have lower := advance_le hpq prime (steps p)
    have base := lower.trans (Nat.le_self_pow positive.ne' q)
    have tail := ih (weaken (by omega : advance (steps p) p+1 ≤ q+2) rest)
    exact Nat.mul_le_mul base tail

private def ceiling : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r+1 => let q := advance (steps p) p; limitingIndex q*ceiling (q+1) r

theorem ceiling_nonneg {p : ℕ} (positive : 1 < p) (r : ℕ) : 0 ≤ ceiling p r := by
  induction r generalizing p with
  | zero => simp [ceiling]
  | succ r ih =>
    have qpos := positive.trans_le (advance_ge p (steps p))
    exact mul_nonneg (limitingIndex_nonneg qpos) (ih (by omega))

theorem prod_le_ceiling {p : ℕ} {xs : Coordinates} (positive : 1 < p) (fit : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ ceiling p xs.length := by
  induction xs generalizing p with
  | nil => simp [ceiling]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,_,rest⟩ := fit
    have lower := advance_le hpq prime (steps p)
    have qpos := positive.trans_le (advance_ge p (steps p))
    have first := (index_le_limitingIndex (e:=e) prime.one_lt).trans (limitingIndex_antitone qpos lower)
    have tail := ih (by omega : 1 < advance (steps p) p+1) (weaken (by omega : advance (steps p) p+1 ≤ q+2) rest)
    exact mul_le_mul first tail (coordinate_prod_nonneg xs) (limitingIndex_nonneg qpos)

private def numerator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance (steps p) p; q * numerator (q+1) r

private def denominator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance (steps p) p; (q-1) * denominator (q+1) r

theorem denominator_pos {p : ℕ} (pPos : 1<p) (r : ℕ) : 0<denominator p r := by
  induction r generalizing p with
  | zero => simp [denominator]
  | succ r ih =>
    have lower := advance_ge p (steps p)
    exact Nat.mul_pos (by omega) (ih (by omega))

theorem ceiling_eq {p : ℕ} (pPos : 1<p) (r : ℕ) :
    ceiling p r = (numerator p r : ℚ) / denominator p r := by
  induction r generalizing p with
  | zero => simp [ceiling,numerator,denominator]
  | succ r ih =>
    have lower := advance_ge p (steps p)
    simp only [ceiling,numerator,denominator]
    rw [ih (by omega), limitingIndex, div_mul_div_comm]
    push_cast [Nat.cast_sub (show 1 ≤ advance (steps p) p by omega)] <;> rfl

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ primeTest p = true := by
  change (if primeTest p then p else advance 31 (p+1)) = p ↔
    primeTest p = true
  by_cases test : primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,primeTest_true]
  · exact primeTest_true p


-- Each successive prime must be small enough to extend the interval
-- of divisor sums of the prefix already processed.
private def bounded : ℕ → Coordinates → Prop
  | _, [] => True
  | n, (p,e)::xs => p ≤ n/4 ∧ bounded (n*p^e) xs

private def Candidate (b s q e : ℕ) : Prop :=
  s < 2*b ∧ b*q^e < 10^21 ∧ 2*(b*q^e) < s*powerSum q e

private def avoids (b s q : ℕ) : Prop :=
  let E := s*(q+1)-2*(b*q)
  E ≠ 2 ∧ E ≠ 14

private def Search (n s p r : ℕ) : Prop :=
  ∀ xs : Coordinates, xs.length = r → ∀ q e : ℕ, e = 1 →
    TailFits p (xs ++ [(q,e)]) → Candidate (n*number xs) (s*divisorSum xs) q e →
    bounded n xs ∧ avoids (n*number xs) (s*divisorSum xs) q

private def Power (n s p e r : ℕ) : Prop :=
  ∀ a, e ≤ a → Search (n*p^a) (s*powerSum p a) (p+2) r

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*powerSum q e := by
  rw [divisorSum_append]
  simp [divisorSum]

theorem close_size {n s p r : ℕ} (bound : 10^21 ≤ n*minimum p (r+1)) :
    Search n s p r := by
  intro xs count q e repeated fits candidate
  have size := minimum_le fits
  simp only [List.length_append,List.length_singleton,count,totalNumber] at size
  have total := bound.trans (Nat.mul_le_mul_left n size)
  have actual := candidate.2.1
  simp only [Nat.mul_assoc] at actual
  exact False.elim <| (not_lt_of_ge total) actual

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
  exact False.elim <| (not_le_of_gt candidate.1) le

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
    have absurd := candidate.1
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
  have actual := candidate.2.2
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*powerSum q e at actual
  have full : 2*(n*number tail) < s*divisorSum tail := by
    simpa only [tail,totalNumber,totalSigma,Nat.mul_assoc] using actual
  have nTail : 0<n*number tail := Nat.mul_pos hn (number_pos (tail_primes fits))
  have excessive : (2:ℚ) < ((s*divisorSum tail:ℕ):ℚ)/((n*number tail:ℕ):ℚ) := by
    rw [lt_div_iff₀ (by exact_mod_cast nTail)]
    exact_mod_cast full
  rw [prefix_index] at excessive
  exact False.elim <| (not_lt_of_ge limit) excessive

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

theorem split_power {n s p e r : ℕ}
    (fixed : Search (n*p^e) (s*powerSum p e) (p+2) r)
    (higher : Power n s p (e+1) r) : Power n s p e r := by
  intro a order
  by_cases equal : a=e
  · subst a
    exact fixed
  · exact higher a (by omega)

theorem split_prime {n s p r : ℕ} (odd : Odd p) (small : p ≤ n/4)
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
      simp only [number_cons,divisorSum,List.map_cons,List.prod_cons,← Nat.mul_assoc] at candidate ⊢
      have good := take prime a positive xs size q e repeated rest candidate
      exact ⟨⟨small,good.1⟩,good.2⟩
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
        have low := candidate.1
        simp only [number_cons,divisorSum,List.map_cons,List.prod_cons,← Nat.mul_assoc] at low
        have high' := prefix_high_mono n s p' positive initial
        rw [← Nat.mul_assoc] at high'
        exact False.elim <| low.not_ge (Nat.mul_le_mul high' (number_le_sigma xs))
      · have separated : B+2 ≤ p' := by
          obtain ⟨u,hu⟩ := oddB
          obtain ⟨v,hv⟩ := odd'
          omega
        exact after ((p',a)::xs) length q e repeated ⟨separated,primeBound,prime,odd',positive,rest⟩ candidate


-- With q occurring once, E = s - q(2b - s). Test divisibility before considering q.
private def misses (n s k : ℕ) : Bool := !(Nat.beq ((s-k)%(2*n-s)) 0)
private def fterm (n s : ℕ) : Bool :=
  Nat.ble (2*n) s || (misses n s 2 && misses n s 14)

private theorem fterm_sound {n s p : ℕ} (h : fterm n s = true) : Search n s p 0 := by
  simp only [fterm,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at h
  rcases h with hi | ⟨h2,h14⟩
  · exact close_high hi
  intro xs hxs q e he _ candidate
  have : xs = [] := List.eq_nil_iff_length_eq_zero.mpr hxs
  subst xs e
  simp only [number,divisorSum,List.map_nil,List.prod_nil,Nat.mul_one] at candidate ⊢
  have skip (k : ℕ) (hpos : 0 < k) (hk : misses n s k = true) : s*(q+1)-2*(n*q) ≠ k := by
    intro eq
    have hd : s-k = (2*n-s)*q := by
      rw [Nat.sub_mul]
      simp only [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] at eq
      omega
    simp [misses,hd] at hk
  exact ⟨trivial,skip 2 (by decide) h2,skip 14 (by decide) h14⟩

private inductive State where
  | scan (n s p r : ℕ)
  | power (n s p e r : ℕ)
  deriving DecidableEq

private def State.Closed : State → Prop
  | .scan n s p r => Search n s p r
  | .power n s p e r => Power n s p e r


private def bisectOdd (test : ℕ → Bool) (start : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => start+2*lo
  | fuel+1, lo, hi =>
      if lo+1 < hi then
        let mid := (lo+hi)/2
        if test (start+2*mid) then bisectOdd test start fuel mid hi
        else bisectOdd test start fuel lo mid
      else start+2*lo

private def fprime (p : ℕ) : Bool :=
  cond (Nat.ble 1024 p) (trial p 10 2) (Nat.beq ((0x28220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac >>> p) % 2) 1)
private def fadv (p : ℕ) : ℕ := cond (Nat.ble 1024 p) p ((encodedAdvances >>> (11*p)) % 2048)
private def fmin : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, p => fadv p * fmin r (fadv p+1)
private def fnum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, p => fadv p * fnum r (fadv p+1)
private def fden : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, p => (fadv p-1) * fden r (fadv p+1)
private def fsimple : State → Bool
  | .scan n s p r => Nat.ble (2*n) s || (Nat.ble (10^21) (n*fmin (r+1) p) ||
      ((Nat.ble 2 p && Nat.ble (s*fnum (r+1) p) (2*n*fden (r+1) p))))
  | .power n s p e r => Nat.ble (2*(n*p^e)) (s*powerSum p e) ||
      ((Nat.ble 1 p && Nat.ble (10^21) ((n*p^e)*fmin (r+1) (p+2))) ||
      ((Nat.ble 2 p && Nat.ble (s*p*fnum (r+1) (p+2)) (2*n*(p-1)*fden (r+1) (p+2)))))
-- The gcd divides every possible excess. If it rules out both holes,
-- only the bound on the final base prime still has to be checked.
private def shortcut (n s r : ℕ) : Bool :=
  let g := Nat.gcd (2*n) s
  Nat.beq r 1 && (!(Nat.beq (2%g) 0) && !(Nat.beq (14%g) 0)) &&
    fsimple (.scan n s (n/4+1) 1)

private def fhigh (n s p : ℕ) : Bool := Nat.ble (2*n*p) (s*(1+p))
private def fauto : ℕ → State → Bool
  | _, .scan n s p 0 => fterm n s
  | 0, st => fsimple st
  | fuel+1, .power n s p e r => fsimple (.power n s p e r) ||
      (fauto fuel (.scan (n*p^e) (s*powerSum p e) (p+2) r) && fauto fuel (.power n s p (e+1) r))
  | fuel+1, .scan n s p (r+1) => fsimple (.scan n s p (r+1)) || (shortcut n s (r+1) ||
      cond (fhigh n s p)
        (let high := bisectOdd (fhigh n s) p 64 0 ((Nat.sqrt ((10^21)/n)+2-p)/2+1)
         Nat.beq (high%2) 1 && (fhigh n s high && fauto fuel (.scan n s (high+2) (r+1))))
        (Nat.beq (p%2) 1 && Nat.ble p (n/4) && (fauto fuel (.scan n s (p+2) (r+1)) &&
          cond (fprime p) (fauto fuel (.power n s p 1 r)) true)))

set_option maxRecDepth 100000 in
private theorem bitmapChecked : (List.range 1024).all (fun p =>
    Nat.beq ((0x28220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac >>> p) % 2) 1 == primeFast p) = true := by decide +kernel

private theorem fprime_of_prime {p : ℕ} (hp : p.Prime) : fprime p = true := by
  rw [fprime]
  cases test : Nat.ble 1024 p with
  | true =>
    have large := Nat.le_of_ble_eq_true test
    apply (trial_true ..).mpr
    intro d lo hi hd
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
  | false =>
    have small : p < 1024 := by
      by_contra! large
      rw [Nat.ble_eq_true_of_le large] at test
      exact absurd test (by simp)
    exact (eq_of_beq (List.all_eq_true.mp bitmapChecked p (List.mem_range.mpr small))).trans
      ((primeFast_true p).mpr hp)

private theorem fadv_eq (p : ℕ) : fadv p = advance (steps p) p := by
  rw [fadv,steps]
  cases test : Nat.ble 1024 p with
  | true =>
    have large := Nat.le_of_ble_eq_true test
    simp only [cond_true,if_neg (not_lt_of_ge large),advance]
  | false =>
    have small : p < 1024 := by
      by_contra! large
      rw [Nat.ble_eq_true_of_le large] at test
      exact absurd test (by simp)
    rw [if_pos small,← cachedAdvance_eq,cachedAdvance,if_pos small]
    rfl

private theorem fmin_eq (r p : ℕ) : fmin r p = minimum p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    simp only [fmin,minimum,fadv_eq,ih]

private theorem fnum_eq (r p : ℕ) : fnum r p = numerator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [fnum,numerator,fadv_eq,ih]

private theorem fden_eq (r p : ℕ) : fden r p = denominator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [fden,denominator,fadv_eq,ih]

private theorem fsimple_sound {st : State} (verified : fsimple st = true) : st.Closed := by
  cases st with
  | scan n s p r =>
    simp only [fsimple,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,fmin_eq,fnum_eq,fden_eq] at verified
    rcases verified with high | size | ⟨positive,low⟩
    · exact close_high high
    · exact close_size size
    · exact close_low positive low
  | power n s p e r =>
    simp only [fsimple,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,fmin_eq,fnum_eq,fden_eq] at verified
    rcases verified with high | ⟨positive,size⟩ | ⟨positive,low⟩
    · exact close_power_high high
    · exact close_power_size positive size
    · exact close_power_low positive low

private theorem shortcut_sound {n s p r : ℕ} (h : shortcut n s r = true) : Search n s p r := by
  simp only [shortcut,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] at h
  obtain ⟨⟨rfl,⟨h2,h14⟩⟩,last⟩ := h
  intro xs len q e he fit cand
  obtain ⟨⟨t,f⟩,rfl⟩ := List.length_eq_one_iff.mp len
  by_cases large : (n/4+1) ≤ t
  · exact fsimple_sound last [(t,f)] rfl q e he ⟨large,fit.2⟩ cand
  let g := Nat.gcd (2*n) s
  have lhs : g ∣ s*divisorSum [(t,f)]*(q+1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _) _
  have rhs : g ∣ 2*(n*number [(t,f)]*q) := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _
  have dvd := Nat.dvd_sub lhs rhs
  refine ⟨⟨by omega,trivial⟩,?_,?_⟩ <;>
    intro eq <;> rw [eq] at dvd <;> have := Nat.mod_eq_zero_of_dvd dvd <;> simp_all [g]

private theorem odd_of_beq {p : ℕ} (h : Nat.beq (p%2) 1 = true) : Odd p :=
  Nat.odd_iff.mpr (Nat.eq_of_beq_eq_true h)

private theorem fauto_sound {fuel : ℕ} {st : State} (verified : fauto fuel st = true) : st.Closed := by
  induction fuel generalizing st with
  | zero =>
    cases st with
    | power n s p e r => exact fsimple_sound verified
    | scan n s p r =>
      cases r with
      | zero => exact fterm_sound verified
      | succ r => exact fsimple_sound verified
  | succ fuel ih =>
    cases st with
    | power n s p e r =>
      simp only [fauto,Bool.or_eq_true,Bool.and_eq_true] at verified
      rcases verified with simple | branch
      · exact fsimple_sound simple
      · exact split_power (ih branch.1) (ih branch.2)
    | scan n s p r =>
      cases r with
      | zero => exact fterm_sound verified
      | succ r =>
        simp only [fauto,Bool.or_eq_true] at verified
        rcases verified with simple | quick | branch
        · exact fsimple_sound simple
        · exact shortcut_sound quick
        · cases upper : fhigh n s p with
          | true =>
            simp only [upper,cond_true,Bool.and_eq_true] at branch
            exact split_jump (odd_of_beq branch.1) (Nat.le_of_ble_eq_true branch.2.1) (ih branch.2.2)
          | false =>
            simp only [upper,cond_false,Bool.and_eq_true] at branch
            apply split_prime (odd_of_beq branch.1.1) (Nat.le_of_ble_eq_true branch.1.2) (ih branch.2.1)
            intro prime
            have isPrime : fprime p = true := fprime_of_prime prime
            exact ih (by simpa only [isPrime,cond_true] using branch.2.2)




-- Check consecutive odd bases in blocks so that individual kernel
-- computations stay small even when the last free prime is large.
private def spanOk (n s r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, p => Nat.beq (p%2) 1 && Nat.ble p (n/4) &&
      (cond (fprime p) (fauto 30000 (.power n s p 1 r)) true && spanOk n s r k (p+2))

private theorem span_sound {n s r k p : ℕ} (ok : spanOk n s r k p = true) :
    Search n s (p+2*k) (r+1) → Search n s p (r+1) := by
  induction k generalizing p with
  | zero => exact id
  | succ k ih =>
    intro after
    simp only [spanOk,Bool.and_eq_true] at ok
    rw [show p+2*(k+1) = p+2+2*k by omega] at after
    apply split_prime (odd_of_beq ok.1.1) (Nat.le_of_ble_eq_true ok.1.2) (ih ok.2.2 after)
    intro hp
    have good := ok.2.1
    rw [fprime_of_prime hp,cond_true] at good
    exact fauto_sound good

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked : Power 75 124 7 1 3 := by
  have h0 := @fauto_sound 30000 (.scan 9975 19840 21 2) (by decide +kernel)
  have h1 := @fauto_sound 30000 (.scan 189525 377952 21 2) (by decide +kernel)
  have h2 := @fauto_sound 30000 (.scan 3600975 7182080 21 2) (by decide +kernel)
  have h3 := @span_sound 68418525 136460512 1 2 363 (by decide +kernel)
  have h4 := @span_sound 25109598675 50217468416 0 5090 29047 (by decide +kernel)
  have h5 := @span_sound 25109598675 50217468416 0 5132 39227 (by decide +kernel)
  have h6 := @fauto_sound 30000 (.scan 25109598675 50217468416 49491 1) (by decide +kernel)
  have h7 := @fauto_sound 30000 (.power 68418525 136460512 367 2 1) (by decide +kernel)
  have h8 := @span_sound 68418525 136460512 1 2 369 (by decide +kernel)
  have h9 := @span_sound 25520109825 51036231488 0 4961 12797 (by decide +kernel)
  have h10 := @fauto_sound 30000 (.scan 25520109825 51036231488 22719 1) (by decide +kernel)
  have h11 := @fauto_sound 30000 (.power 68418525 136460512 373 2 1) (by decide +kernel)
  have h12 := @span_sound 68418525 136460512 1 11 375 (by decide +kernel)
  have h13 := @span_sound 68418525 136460512 1 11 397 (by decide +kernel)
  have h14 := @span_sound 68418525 136460512 1 7 419 (by decide +kernel)
  have h15 := @span_sound 68418525 136460512 1 14 433 (by decide +kernel)
  have h16 := @span_sound 68418525 136460512 1 21 461 (by decide +kernel)
  have h17 := @span_sound 68418525 136460512 1 27 503 (by decide +kernel)
  have h18 := @span_sound 68418525 136460512 1 22 557 (by decide +kernel)
  have h19 := @span_sound 68418525 136460512 1 30 601 (by decide +kernel)
  have h20 := @span_sound 68418525 136460512 1 41 661 (by decide +kernel)
  have h21 := @span_sound 68418525 136460512 1 60 743 (by decide +kernel)
  have h22 := @fauto_sound 30000 (.scan 68418525 136460512 863 2) (by decide +kernel)
  have h23 := @fauto_sound 30000 (.scan 1299951975 2592750720 21 2) (by decide +kernel)
  have h24 := @span_sound 24699087525 49262264672 1 47 363 (by decide +kernel)
  have h25 := @span_sound 24699087525 49262264672 1 57 457 (by decide +kernel)
  have h26 := @span_sound 24699087525 49262264672 1 81 571 (by decide +kernel)
  have h27 := @fauto_sound 30000 (.scan 24699087525 49262264672 733 2) (by decide +kernel)
  have h28 := @fauto_sound 30000 (.power 525 992 19 7 2) (by decide +kernel)
  have h29 := @span_sound 525 992 2 1 21 (by decide +kernel)
  have h30 := @fauto_sound 30000 (.scan 12075 23808 25 2) (by decide +kernel)
  have h31 := @span_sound 277725 548576 1 8 81 (by decide +kernel)
  have h32 := @span_sound 277725 548576 1 30 97 (by decide +kernel)
  have h33 := @fauto_sound 30000 (.scan 277725 548576 157 2) (by decide +kernel)
  have h34 := @fauto_sound 30000 (.scan 6387675 12618240 25 2) (by decide +kernel)
  have h35 := @span_sound 146916525 290220512 1 35 81 (by decide +kernel)
  have h36 := @fauto_sound 30000 (.scan 146916525 290220512 151 2) (by decide +kernel)
  have h37 := @fauto_sound 30000 (.power 525 992 23 5 2) (by decide +kernel)
  have h38 := @span_sound 525 992 2 2 25 (by decide +kernel)
  have h39 := @fauto_sound 30000 (.scan 15225 29760 31 2) (by decide +kernel)
  have h40 := @span_sound 441525 864032 1 3 47 (by decide +kernel)
  have h41 := @fauto_sound 30000 (.scan 441525 864032 53 2) (by decide +kernel)
  have h42 := @fauto_sound 30000 (.scan 12804225 25057920 31 2) (by decide +kernel)
  have h43 := @fauto_sound 30000 (.scan 371322525 726680672 31 2) (by decide +kernel)
  have h44 := @fauto_sound 30000 (.power 525 992 29 5 2) (by decide +kernel)
  have h45 := @span_sound 525 992 2 3 31 (by decide +kernel)
  have h46 := @span_sound 525 992 2 2 37 (by decide +kernel)
  have h47 := @span_sound 525 992 2 1 41 (by decide +kernel)
  have h48 := @fauto_sound 30000 (.scan 525 992 43 3) (by decide +kernel)
  have h49 := @span_sound 3675 7068 2 5 27 (by decide +kernel)
  have h50 := @span_sound 3675 7068 2 11 37 (by decide +kernel)
  have h51 := @fauto_sound 30000 (.scan 3675 7068 59 3) (by decide +kernel)
  have h52 := @span_sound 25725 49600 2 2 27 (by decide +kernel)
  have h53 := @span_sound 25725 49600 2 6 31 (by decide +kernel)
  have h54 := @fauto_sound 30000 (.scan 25725 49600 43 3) (by decide +kernel)
  have h55 := @fauto_sound 30000 (.scan 5222175 10419720 31 2) (by decide +kernel)
  have h56 := @span_sound 151443075 302519204 1 14 825 (by decide +kernel)
  have h57 := @span_sound 129180942975 258351400216 0 5054 24639 (by decide +kernel)
  have h58 := @span_sound 129180942975 258351400216 0 5112 34747 (by decide +kernel)
  have h59 := @fauto_sound 30000 (.scan 129180942975 258351400216 44971 1) (by decide +kernel)
  have h60 := @fauto_sound 30000 (.power 151443075 302519204 853 2 1) (by decide +kernel)
  have h61 := @span_sound 151443075 302519204 1 11 855 (by decide +kernel)
  have h62 := @span_sound 132815576775 265611861112 0 4975 13769 (by decide +kernel)
  have h63 := @fauto_sound 30000 (.scan 132815576775 265611861112 23719 1) (by decide +kernel)
  have h64 := @fauto_sound 30000 (.power 151443075 302519204 877 2 1) (by decide +kernel)
  have h65 := @span_sound 151443075 302519204 1 2 879 (by decide +kernel)
  have h66 := @span_sound 133724235225 267426976336 0 4952 12443 (by decide +kernel)
  have h67 := @fauto_sound 30000 (.scan 133724235225 267426976336 22347 1) (by decide +kernel)
  have h68 := @fauto_sound 30000 (.power 151443075 302519204 883 2 1) (by decide +kernel)
  have h69 := @span_sound 151443075 302519204 1 26 885 (by decide +kernel)
  have h70 := @span_sound 151443075 302519204 1 15 937 (by decide +kernel)
  have h71 := @span_sound 151443075 302519204 1 12 967 (by decide +kernel)
  have h72 := @span_sound 151443075 302519204 1 3 991 (by decide +kernel)
  have h73 := @span_sound 151443075 302519204 1 18 997 (by decide +kernel)
  have h74 := @span_sound 151443075 302519204 1 15 1033 (by decide +kernel)
  have h75 := @span_sound 151443075 302519204 1 15 1063 (by decide +kernel)
  have h76 := @span_sound 151443075 302519204 1 15 1093 (by decide +kernel)
  have h77 := @span_sound 151443075 302519204 1 39 1123 (by decide +kernel)
  have h78 := @span_sound 151443075 302519204 1 18 1201 (by decide +kernel)
  have h79 := @span_sound 151443075 302519204 1 33 1237 (by decide +kernel)
  have h80 := @span_sound 151443075 302519204 1 60 1303 (by decide +kernel)
  have h81 := @span_sound 151443075 302519204 1 30 1423 (by decide +kernel)
  have h82 := @span_sound 151443075 302519204 1 72 1483 (by decide +kernel)
  have h83 := @span_sound 151443075 302519204 1 57 1627 (by decide +kernel)
  have h84 := @span_sound 151443075 302519204 1 45 1741 (by decide +kernel)
  have h85 := @span_sound 151443075 302519204 1 111 1831 (by decide +kernel)
  have h86 := @fauto_sound 30000 (.scan 151443075 302519204 2053 2) (by decide +kernel)
  have h87 := @fauto_sound 30000 (.scan 4391849175 8773404240 31 2) (by decide +kernel)
  have h88 := @fauto_sound 30000 (.power 180075 347324 29 4 2) (by decide +kernel)
  have h89 := @span_sound 180075 347324 2 3 31 (by decide +kernel)
  have h90 := @span_sound 6662775 13198312 1 22 105 (by decide +kernel)
  have h91 := @fauto_sound 30000 (.scan 6662775 13198312 149 2) (by decide +kernel)
  have h92 := @fauto_sound 30000 (.power 180075 347324 37 2 2) (by decide +kernel)
  have h93 := @span_sound 180075 347324 2 1 39 (by decide +kernel)
  have h94 := @fauto_sound 30000 (.scan 7383075 14587608 43 2) (by decide +kernel)
  have h95 := @span_sound 302706075 598439252 1 46 87 (by decide +kernel)
  have h96 := @fauto_sound 30000 (.scan 302706075 598439252 179 2) (by decide +kernel)
  have h97 := @fauto_sound 30000 (.power 180075 347324 41 3 2) (by decide +kernel)
  have h98 := @span_sound 7743225 15282256 1 38 75 (by decide +kernel)
  have h99 := @fauto_sound 30000 (.scan 7743225 15282256 151 2) (by decide +kernel)
  have h100 := @fauto_sound 30000 (.power 180075 347324 43 2 2) (by decide +kernel)
  have h101 := @span_sound 180075 347324 2 1 45 (by decide +kernel)
  have h102 := @fauto_sound 30000 (.scan 8463525 16671552 49 2) (by decide +kernel)
  have h103 := @fauto_sound 30000 (.scan 397785675 783910268 49 2) (by decide +kernel)
  have h104 := @fauto_sound 30000 (.power 180075 347324 47 3 2) (by decide +kernel)
  have h105 := @span_sound 180075 347324 2 2 49 (by decide +kernel)
  have h106 := @fauto_sound 30000 (.scan 9543975 18755496 55 2) (by decide +kernel)
  have h107 := @span_sound 505830675 994388612 1 1 59 (by decide +kernel)
  have h108 := @fauto_sound 30000 (.scan 505830675 994388612 61 2) (by decide +kernel)
  have h109 := @fauto_sound 30000 (.power 180075 347324 53 3 2) (by decide +kernel)
  have h110 := @span_sound 180075 347324 2 3 55 (by decide +kernel)
  have h111 := @span_sound 180075 347324 2 3 61 (by decide +kernel)
  have h112 := @fauto_sound 30000 (.scan 180075 347324 67 3) (by decide +kernel)
  have h113 := @span_sound 1260525 2431392 2 4 29 (by decide +kernel)
  have h114 := @span_sound 1260525 2431392 2 18 37 (by decide +kernel)
  have h115 := @fauto_sound 30000 (.scan 1260525 2431392 73 3) (by decide +kernel)
  have h116 := @span_sound 8823675 17019868 2 4 29 (by decide +kernel)
  have h117 := @span_sound 326475975 646754984 1 13 105 (by decide +kernel)
  have h118 := @fauto_sound 30000 (.scan 326475975 646754984 131 2) (by decide +kernel)
  have h119 := @fauto_sound 30000 (.power 8823675 17019868 37 2 2) (by decide +kernel)
  have h120 := @span_sound 8823675 17019868 2 2 39 (by decide +kernel)
  have h121 := @span_sound 8823675 17019868 2 2 43 (by decide +kernel)
  have h122 := @span_sound 8823675 17019868 2 3 47 (by decide +kernel)
  have h123 := @span_sound 8823675 17019868 2 4 53 (by decide +kernel)
  have h124 := @span_sound 8823675 17019868 2 6 61 (by decide +kernel)
  have h125 := @fauto_sound 30000 (.scan 8823675 17019868 73 3) (by decide +kernel)
  have h126 := @span_sound 61765725 119139200 2 12 29 (by decide +kernel)
  have h127 := @fauto_sound 30000 (.scan 61765725 119139200 53 3) (by decide +kernel)
  have h128 := @fauto_sound 30000 (.scan 432360075 833974524 9 3) (by decide +kernel)
  have h129 := @span_sound 3026520525 5837821792 2 6 29 (by decide +kernel)
  have h130 := @span_sound 3026520525 5837821792 2 6 41 (by decide +kernel)
  have h131 := @fauto_sound 30000 (.scan 3026520525 5837821792 53 3) (by decide +kernel)
  have h132 := @span_sound 21185643675 40864752668 2 9 29 (by decide +kernel)
  have h133 := @fauto_sound 30000 (.scan 21185643675 40864752668 47 3) (by decide +kernel)
  have h134 := @fauto_sound 30000 (.power 75 124 7 11 3) (by decide +kernel)
  exact (split_power (split_jump (B := 17) (by decide) (by decide) (split_prime (by decide) (by decide) (h29 (split_prime (by decide) (by decide) (h38 (split_prime (by decide) (by decide) (h45 (h46 (h47 h48))) (fun _ => (split_power h39 (split_power (split_jump (B := 45) (by decide) (by decide) (h40 h41)) (split_power h42 (split_power h43 h44))))))) (fun _ => (split_power h30 (split_power (split_jump (B := 79) (by decide) (by decide) (h31 (h32 h33))) (split_power h34 (split_power (split_jump (B := 79) (by decide) (by decide) (h35 h36)) h37))))))) (fun _ => (split_power h0 (split_power h1 (split_power h2 (split_power (split_jump (B := 361) (by decide) (by decide) (h3 (split_prime (by decide) (by decide) (h8 (split_prime (by decide) (by decide) (h12 (h13 (h14 (h15 (h16 (h17 (h18 (h19 (h20 (h21 h22)))))))))) (fun _ => (split_power (split_jump (B := 12795) (by decide) (by decide) (h9 h10)) h11)))) (fun _ => (split_power (split_jump (B := 29045) (by decide) (by decide) (h4 (h5 h6))) h7))))) (split_power h23 (split_power (split_jump (B := 361) (by decide) (by decide) (h24 (h25 (h26 h27)))) h28))))))))) (split_power (split_jump (B := 25) (by decide) (by decide) (h49 (h50 h51))) (split_power (split_jump (B := 25) (by decide) (by decide) (h52 (h53 h54))) (split_power (split_jump (B := 27) (by decide) (by decide) (split_prime (by decide) (by decide) (h89 (split_prime (by decide) (by decide) (h93 (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (h101 (split_prime (by decide) (by decide) (h105 (split_prime (by decide) (by decide) (h110 (h111 h112)) (fun _ => (split_power h106 (split_power (split_jump (B := 57) (by decide) (by decide) (h107 h108)) h109))))) (fun _ => (split_power h102 (split_power h103 h104))))) (fun _ => (split_power (split_jump (B := 73) (by decide) (by decide) (h98 h99)) h100))) (fun _ => (split_power h94 (split_power (split_jump (B := 85) (by decide) (by decide) (h95 h96)) h97))))) (fun _ => (split_power (split_jump (B := 103) (by decide) (by decide) (h90 h91)) h92)))) (fun _ => (split_power h55 (split_power (split_jump (B := 823) (by decide) (by decide) (h56 (split_prime (by decide) (by decide) (h61 (split_prime (by decide) (by decide) (h65 (split_prime (by decide) (by decide) (h69 (h70 (h71 (h72 (h73 (h74 (h75 (h76 (h77 (h78 (h79 (h80 (h81 (h82 (h83 (h84 (h85 h86))))))))))))))))) (fun _ => (split_power (split_jump (B := 12441) (by decide) (by decide) (h66 h67)) h68)))) (fun _ => (split_power (split_jump (B := 13767) (by decide) (by decide) (h62 h63)) h64)))) (fun _ => (split_power (split_jump (B := 24637) (by decide) (by decide) (h57 (h58 h59))) h60))))) (split_power h87 h88)))))) (split_power (split_jump (B := 27) (by decide) (by decide) (h113 (h114 h115))) (split_power (split_jump (B := 27) (by decide) (by decide) (h116 (split_prime (by decide) (by decide) (h120 (h121 (h122 (h123 (h124 h125))))) (fun _ => (split_power (split_jump (B := 103) (by decide) (by decide) (h117 h118)) h119))))) (split_power (split_jump (B := 27) (by decide) (by decide) (h126 h127)) (split_power h128 (split_power (split_jump (B := 27) (by decide) (by decide) (h129 (h130 h131))) (split_power (split_jump (B := 27) (by decide) (by decide) (h132 h133)) h134))))))))))


private def pre (a : ℕ) : Coordinates := [(3,1),(5,2),(7,a)]

private def seed : CentralCoverData :=
  let ds := (sortedDivisors (pre 1)).takeWhile (· < 525)
  ⟨ds, [], 18, ds.sum - 18⟩

set_option maxRecDepth 10000 in
private theorem firstCover {a : ℕ} (ha : 0 < a) :
    let m := number (pre a)
    Covered m.properDivisors 18 ((∑ x ∈ m.properDivisors, x)-18) ∧
    DenseLowSums m.properDivisors 18 2 ∧
    (∀ k < 18, k%4 = 2 → k ≠ 2 → k ≠ 14 → HasSubsetSum m.properDivisors k) := by
  intro m
  have valid : PrimeCoordinates (pre 1) := by
    simp [pre,PrimeCoordinates,Nat.prime_three,Nat.prime_five,show Nat.Prime 7 by decide]
  have hsum : ∑ x ∈ (525 : ℕ).properDivisors, x = 467 := properSum_of_validCoordinates valid
  have ok : seed.ok 525 467 = true := by decide +kernel
  have cov := CentralCoverData.sound hsum ok
  obtain ⟨nd,sub⟩ := CentralCoverData.seed_sound ok
  have dense := (lowDensityOk_sound (C := 18) (G := 2) nd (by decide +kernel)).mono sub
  have eq : m = 525 * 7^(a-1) := by
    have aeq : 7^a = 7*7^(a-1) := by rw [← pow_succ',Nat.sub_add_cancel ha]
    simp only [m,pre,number,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,aeq]
    ring
  rw [eq]
  have sub' := properDivisors_subset_of_dvd (by positivity : 0 < 525*7^(a-1)) (dvd_mul_right 525 _)
  refine ⟨cover_mul_existing_prime_factors (by decide) (by positivity) (by decide : 0 < 2)
    (by omega) (hsum.symm ▸ cov) dense ?_,dense.mono sub',?_⟩
  · intro q hq hqf
    have eq := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hqf)
    subst q
    refine ⟨by decide,?_⟩
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact le_trans (by decide +kernel : 7*2+2*18 ≤ ordCompl[7] 525)
      (le_trans (Nat.le_add_left _ _) (Nat.le_succ _))
  · intro k hk hmod h2 h14
    have bits : (subsetBits seed.seed).testBit k = true := by
      have : k = 6 ∨ k = 10 := by omega
      rcases this with rfl|rfl <;> decide +kernel
    obtain ⟨S,hS,sum⟩ := testBit_subsetBits nd bits
    exact ⟨S,hS.trans (sub.trans sub'),sum⟩

private def Wide (xs : Coordinates) : Prop :=
  525 ≤ number xs ∧ 124*number xs ≤ 75*divisorSum xs

private theorem firstWide {a : ℕ} (ha : 0 < a) : Wide (pre a) := by
  have first := Nat.le_self_pow ha.ne' 7
  have h := powerSum_ge_pow 7 a
  change 525 ≤ 3^1*(5^2*(7^a*1)) ∧
    124*(3^1*(5^2*(7^a*1))) ≤ 75*(4*(31*(powerSum 7 a*1)))
  simp only [pow_one,Nat.mul_one]
  omega

private theorem nextWide {xs : Coordinates} (h : Wide xs) {r c : ℕ} (hr : 9 ≤ r)
    (hc : 0 < c) : Wide (xs ++ [(r,c)]) := by
  have lo := Nat.mul_le_mul h.1 (hr.trans (Nat.le_self_pow hc.ne' r))
  have hi := Nat.mul_le_mul h.2 (powerSum_ge_pow r c)
  simp only [Nat.mul_assoc] at hi
  rw [Wide,number_append,divisorSum_append]
  change 525 ≤ number xs*(r^c*1) ∧ 124*(number xs*(r^c*1)) ≤ 75*(divisorSum xs*(powerSum r c*1))
  simp only [Nat.mul_one]
  omega

private theorem fitsWide {xs : Coordinates} (h : Wide xs) {r : ℕ} (hr : 9 ≤ r) (hi : r ≤ number xs/4) :
    r*2+2*18 ≤ divisorSum xs - number xs + 1 ∧
    number xs + 2*18 ≤ (r+1)*(divisorSum xs - number xs) + 1 := by
  obtain ⟨lo,ratio⟩ := h
  have := Nat.mul_le_mul_right (divisorSum xs - number xs) (by omega : 3 ≤ r+1)
  omega

private def represented (D : Finset ℕ) (u : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = u

private def central (D : Finset ℕ) (L : ℕ) : Prop :=
  ∀ u, L ≤ u → u + L ≤ ∑ d ∈ D, d → represented D u

/-- A central interval and zero give the required predecessor at every position below the total. -/
theorem central_gap {D : Finset ℕ} {L k : ℕ} (cover : central D L)
    (wide : 2*L ≤ ∑ d ∈ D, d) (hk : k < ∑ d ∈ D, d) :
    ∃ i, represented D i ∧ i ≤ k ∧ k < i + (L+1) := by
  by_cases low : k < L
  · exact ⟨0,⟨∅,empty_subset _,sum_empty⟩,by omega,by omega⟩
  · let P := ∑ d ∈ D, d
    change 2*L ≤ P at wide
    change k < P at hk
    let i := min k (P-L)
    have lower : L ≤ i := le_min (by omega) (by omega)
    have ile : i ≤ k := min_le_left _ _
    have cap : i ≤ P-L := min_le_right _ _
    refine ⟨i,cover i lower (by change i+L ≤ P; omega),ile,?_⟩
    by_cases inRange : k ≤ P-L
    · rw [show i = k from min_eq_left inRange]
      omega
    · rw [show i = P-L from min_eq_right (by omega)]
      omega

private def representedInt (D : Finset ℕ) (u : ℤ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, (d : ℤ) = u

private theorem cast_represented {D : Finset ℕ} {u : ℕ} (h : represented D u) :
    representedInt D u := by
  obtain ⟨S,sub,sumEq⟩ := h
  exact ⟨S,sub,by rw [← Nat.cast_sum,sumEq]⟩

theorem central_int {D : Finset ℕ} {L : ℕ} (cover : central D L) {y : ℤ}
    (low : (L : ℤ) ≤ y) (high : y ≤ (∑ e ∈ D, (e : ℤ)) - L) : representedInt D y := by
  have yNat : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by omega)
  have lowNat : L ≤ y.toNat := by exact_mod_cast (show (L : ℤ) ≤ y.toNat by rwa [yNat])
  have highNat : y.toNat + L ≤ ∑ e ∈ D, e := by
    rw [← Nat.cast_sum] at high
    exact_mod_cast (show (y.toNat : ℤ) + L ≤ ((∑ e ∈ D, e : ℕ) : ℤ) by
      rw [yNat]
      omega)
  simpa only [yNat] using cast_represented (cover y.toNat lowNat highNat)

theorem gap_int {D : Finset ℕ} {L : ℕ} (cover : central D L) (width : 2*L ≤ ∑ d ∈ D, d)
    {k : ℤ} (zero : 0 ≤ k) (high : k < ∑ d ∈ D, (d : ℤ)) :
    ∃ i : ℤ, representedInt D i ∧ k-(L+1 : ℤ) < i ∧ i ≤ k := by
  have kNat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg zero
  have smaller : k.toNat < ∑ d ∈ D, d := by
    rw [← Nat.cast_sum] at high
    exact_mod_cast (show (k.toNat : ℤ) < ((∑ d ∈ D, d : ℕ) : ℤ) by rwa [kNat])
  obtain ⟨i,represented,below,above⟩ := central_gap cover width smaller
  refine ⟨i,cast_represented represented,?_,?_⟩
  · have translated : (k.toNat : ℤ) < (i : ℤ) + (L+1 : ℤ) := by exact_mod_cast above
    rw [kNat] at translated
    omega
  · rw [← kNat]
    exact_mod_cast below
open ArithmeticFunction

private theorem coordinates {b q : ℕ} (ho : Odd (b*q)) (hq : q.Prime)
    (h3 : b.factorization 3 = 1) (h5 : 5 ∣ b) (hv : b.factorization 5 = 2)
    (hc : (b*q).primeFactors.card = 7) (h7 : 7 ∣ b)
    (largest : ∀ p ∈ b.primeFactors, p < q) :
    ∃ a p d r c t f : ℕ, 0 < a ∧ primeCoordinates b = pre a ++ [(p,d),(r,c),(t,f)] ∧
      TailFits 9 [(p,d),(r,c),(t,f),(q,1)] := by
  have ob := ho.of_dvd_nat (dvd_mul_right b q)
  have h3d := (Nat.prime_three.dvd_iff_one_le_factorization ob.pos.ne').mpr h3.ge
  have pf := fangSupportPrefix_of_divisibility (next := 9) (ps := [3,5,7]) ob
    (by decide) (by decide) (by
      intro p hp lt
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | omega | simp [h3d,h5,h7])
  let tail := b.primeFactors.filter (9 ≤ ·)
  have sm (p : ℕ) : p ∈ [3,5,7] ↔ p ∈ b.primeFactors ∧ p < 9 := by
    rw [← List.mem_toFinset, ← pf, Finset.mem_filter]
  have lg (p : ℕ) : p ∈ tail.sort ↔ p ∈ b.primeFactors ∧ 9 ≤ p := by
    simp only [tail,mem_sort,mem_filter]
  have sorted : b.primeFactors.sort = [3,5,7] ++ tail.sort := by
    apply b.primeFactors.sortedLT_sort.pairwise.eq_of_mem_iff
    · refine List.pairwise_append.mpr ⟨by decide,tail.sortedLT_sort.pairwise,?_⟩
      intro p hp r hr
      exact ((sm p).mp hp).2.trans_le ((lg r).mp hr).2
    · intro p
      rw [mem_sort,List.mem_append,sm,lg]
      exact ⟨fun h => (lt_or_ge p 9).imp (And.intro h) (And.intro h),fun h => h.elim And.left And.left⟩
  let ys : Coordinates := tail.sort.map (fun p => (p,b.factorization p))
  have coords : primeCoordinates b = [(3,1),(5,2),(7,b.factorization 7)] ++ ys := by
    simp only [primeCoordinates,sorted,List.map_append,List.map_cons,List.map_nil,h3,hv,ys]
  have card : (b*q).primeFactors.card = b.primeFactors.card+1 := by
    rw [Nat.primeFactors_mul ob.pos.ne' hq.ne_zero,hq.primeFactors,union_singleton]
    exact card_insert_of_notMem fun mem => (lt_irrefl q) (largest q mem)
  have len := primeCoordinates_length b
  rw [coords,List.length_append] at len
  have got : ys.length = 3 := by simp only [List.length_cons,List.length_nil] at len; omega
  have hq7 := largest 7 (Nat.mem_primeFactors.mpr ⟨by decide,h7,ob.pos.ne'⟩)
  have oq := ho.of_dvd_nat (dvd_mul_left q b)
  have inB (x : ℕ×ℕ) (hx : x ∈ ys) : x ∈ primeCoordinates b := by
    rw [coords]; exact List.mem_append_right _ hx
  have fits : TailFits 9 (ys ++ [(q,1)]) := by
    apply tailFits_of_sorted (by decide)
    · intro x hx
      rcases List.mem_append.mp hx with left|right
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp left
        exact ((lg p).mp hp).2
      · rw [List.mem_singleton.mp right]
        change 9 ≤ q
        obtain ⟨k,hk⟩ := oq
        omega
    · intro x hx
      rcases List.mem_append.mp hx with left|right
      · have hx' := inB x left
        exact ⟨(primeCoordinates_prime_pos hx').1,primeCoordinates_odd ob hx',
          (primeCoordinates_prime_pos hx').2⟩
      · rw [List.mem_singleton.mp right]; exact ⟨hq,oq,Nat.zero_lt_one⟩
    · have ord := primeCoordinates_pairwise b
      rw [coords] at ord
      refine List.pairwise_append.mpr ⟨(List.pairwise_append.mp ord).2.1,by simp,?_⟩
      intro x hx y hy
      rw [List.mem_singleton.mp hy]
      exact largest x.1 (mem_primeCoordinates.mp (inB x hx)).1
  obtain ⟨⟨p,d⟩,⟨r,c⟩,⟨t,f⟩,eq⟩ := List.length_eq_three.mp got
  rw [eq] at coords fits
  exact ⟨_,p,d,r,c,t,f,((by decide : Nat.Prime 7).dvd_iff_one_le_factorization ob.pos.ne').mp h7,
    coords,fits⟩

private theorem center {a p d r c t f : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hc : 0 < c) (hf : 0 < f) (lo : 9 ≤ p) (lr : 9 ≤ r) (lt : 9 ≤ t)
    (valid : PrimeCoordinates (pre a ++ [(p,d),(r,c),(t,f)]))
    (bounds : bounded (75*7^a) [(p,d),(r,c),(t,f)]) :
    let b := number (pre a ++ [(p,d),(r,c),(t,f)])
    central b.properDivisors 18 ∧ 7644 ≤ ∑ x ∈ b.properDivisors, x ∧
    (∀ k < 18, k%4 = 2 → k ≠ 2 → k ≠ 14 → HasSubsetSum b.properDivisors k) := by
  intro b
  obtain ⟨cov,dense,small⟩ := firstCover ha
  have w := firstWide ha
  have w' := nextWide w lo hd
  have w'' := nextWide w' lr hc
  have w''' := nextWide w'' lt hf
  have num : number (pre a) = 75*7^a := by
    simp only [pre,number,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring
  have ok : knownTailLiftOk 18 2 (pre a) [(p,d),(r,c),(t,f)] = true := by
    simp only [knownTailLiftOk,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨fitsWide w lo ?_,fitsWide w' lr ?_,fitsWide w'' lt ?_,trivial⟩
    · rw [num]; exact bounds.1
    · rw [number_append,num]; simpa only [number_cons,show number [] = 1 from rfl,mul_one] using bounds.2.1
    · rw [number_append,number_append,num]
      simpa only [number_cons,show number [] = 1 from rfl,mul_one] using bounds.2.2.1
  have width : 2*18 ≤ ∑ x ∈ (number (pre a)).properDivisors, x := by
    rw [properSum_of_validCoordinates (primeCoordinates_left valid)]
    obtain ⟨h1,h2⟩ := w
    omega
  have hcover := knownTailLiftOk_sound valid (by decide : 0<18) (by decide : 0<2) width dense cov ok
  have div : number (pre a) ∣ b := by unfold b; rw [number_append]; exact dvd_mul_right _ _
  refine ⟨fun x hx hw => hcover x hx (Nat.le_sub_of_add_le hw),?_,?_⟩
  · dsimp only [b]
    rw [properSum_of_validCoordinates valid]
    have ratio : 124*number (pre a ++ [(p,d),(r,c),(t,f)]) ≤
        75*divisorSum (pre a ++ [(p,d),(r,c),(t,f)]) := w'''.2
    have huge : 525*9*9*9 ≤ number (pre a ++ [(p,d),(r,c),(t,f)]) := by
      have prod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul w.1
        (lo.trans (Nat.le_self_pow hd.ne' p))) (lr.trans (Nat.le_self_pow hc.ne' r)))
        (lt.trans (Nat.le_self_pow hf.ne' t))
      rw [number_append]
      simpa only [number_cons,show number [] = 1 from rfl,mul_one,Nat.mul_assoc] using prod
    omega
  · intro k hk hmod h2 h14
    obtain ⟨S,hS,sum⟩ := small k hk hmod h2 h14
    exact ⟨S,hS.trans (properDivisors_subset_of_dvd (number_pos valid.1) div),sum⟩

end SevenSearch

open OddWeirdSubproblems SevenSearch ArithmeticFunction Finset in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro b q h3b h5 hv hc h7 hb hq _ cop largest
  dsimp only
  intro bound ho _ proper h3 _ noSubset _ pos remaining
  exfalso
  have hb0 : 0 < b := by omega
  have hq5 := largest 5 (Nat.mem_primeFactors.mpr ⟨Nat.prime_five,h5,hb0.ne'⟩)
  have three : 3 ∣ b := (Nat.prime_three.dvd_mul.mp h3).resolve_right fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
    omega
  have v3 := (Nat.prime_three.dvd_iff_one_le_factorization hb0.ne').mp three
  obtain ⟨a,p,d,r,c,t,f,ha,coords,fits⟩ := coordinates ho hq (le_antisymm h3b v3) h5 hv hc h7 largest
  let xs : Coordinates := [(p,d),(r,c),(t,f)]
  have valid : PrimeCoordinates (pre a ++ [(p,d),(r,c),(t,f)]) := by
    rw [← coords]; exact ⟨fun x hx => (primeCoordinates_prime_pos hx).1,primeCoordinates_pairwise b⟩
  have num : number (primeCoordinates b) = b := primeCoordinates_prod hb0.ne'
  rw [coords] at num
  have sumB : divisorSum (pre a ++ [(p,d),(r,c),(t,f)]) = sigma 1 b := by
    rw [divisorSum_eq valid,num,sigma_one_apply]
  have num' : 75*7^a*number xs = b := by
    change 3^1*(5^2*(7^a*number xs)) = b at num
    simpa only [Nat.mul_assoc,show 75 = 3^1*5^2 by decide] using num
  have sum' : 124*powerSum 7 a*divisorSum xs = sigma 1 b := by
    change 4*(31*(powerSum 7 a*divisorSum xs)) = sigma 1 b at sumB
    simpa only [Nat.mul_assoc,show 124 = 4*31 by decide] using sumB
  have total : sigma 1 (b*q) = sigma 1 b*(q+1) := by
    have one := sigma_one_apply_prime_pow (i:=1) hq
    rw [← powerSum_eq_sum] at one
    rw [isMultiplicative_sigma.map_mul_of_coprime cop]
    simp [powerSum,Nat.add_comm] at one
    rw [one]
  have defB := proper b (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,by
    simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hb0⟩)
  have defS : sigma 1 b < 2*b := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at defB
    omega
  let E := sigma 1 (b*q)-2*(b*q)
  have abundant : 2*(b*q) < sigma 1 (b*q) := by omega
  have cand : Candidate b (sigma 1 b) q 1 := by
    rw [total] at abundant
    simpa [Candidate,powerSum,Nat.add_comm] using And.intro defS (And.intro bound abundant)
  have search := checked a ha xs rfl q 1 rfl fits
  rw [num',sum'] at search
  obtain ⟨bounds,skip⟩ := search cand
  obtain ⟨lo,_,hp,_,hd,pr,_,_,_,hc',rt,_,_,_,hf,_⟩ := fits
  have mid := center ha hd hc' hf lo (by omega) (by omega) valid bounds
  dsimp only at mid
  rw [num] at mid
  obtain ⟨centralB,big,small⟩ := mid
  have four : 4 ∣ sigma 1 (b*q) := by
    rw [total,← sum']
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
  have enough : 2 ≤ (b:ℤ) - ∑ x ∈ b.properDivisors,(x:ℤ) := by
    have evenS : 4 ∣ sigma 1 b := by rw [← sum']; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    rw [← Nat.cast_sum]
    have eq : sigma 1 b = (∑ x ∈ b.properDivisors,x)+b := by
      rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have width : 2*18 ≤ ∑ x ∈ b.properDivisors,x := by omega
  have size : (2*19+1)*(2*18+8*19+8) ≤ ∑ x ∈ b.properDivisors,(x:ℤ) := by
    rw [← Nat.cast_sum]; omega
  have top := (remaining 18 19 (by decide) (by decide) size enough
    (fun _ hl hh => central_int centralB hl hh) (fun _ hl hh => gap_int centralB width hl hh)).1
  have low : E < 18 := by dsimp [E]; omega
  have mod4 : E%4 = 2 := by
    obtain ⟨j,hj⟩ := ho
    dsimp only [E]
    omega
  have notTwo : E ≠ 2 ∧ E ≠ 14 := by dsimp only [E]; rw [total]; exact skip
  obtain ⟨S,hS,sum⟩ := small E low mod4 notTwo.1 notTwo.2
  apply noSubset
  refine ⟨S,hS.trans ?_,?_⟩
  · exact fun x hx => Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp hx).1,hb0.ne'⟩
  · rw [← Nat.cast_sum,sum]
    unfold E
    rw [Int.ofNat_sub abundant.le]
    push_cast
    rfl
