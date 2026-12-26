import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H3.lean
-- Adapted the coordinate and divisor-interval lemmas of @tic-top with Claude Code (#275734).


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


-- Credit: @wholien



/- For 3 with 7 present and 5, 11 and 13 absent, use size and abundancy
   to restrict the first four primes after 7. For small excess use
   prefix gcds and divisor sums, then a residue check on the last pair.
   Adapted Maurizio Parton's prefix bounds with Codex (building on #15985)
   and @eljot1994's bitmap evaluator with Claude Code (#357250). -/
namespace LateSeven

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

private def minimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; q*minimum (q+1) r

private theorem minimum_le {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) :
    minimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [minimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,positive,rest⟩ := fit
    have lower := advance_le hpq prime 32
    have base := lower.trans (Nat.le_self_pow positive.ne' q)
    have tail := ih (weaken (by omega : advance 32 p+1 ≤ q+2) rest)
    exact Nat.mul_le_mul base tail

private def ceiling : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; limitingIndex q*ceiling (q+1) r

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


private def cap (r : ℕ) := 20000

private def bounded : Coordinates → Prop
  | [] => True
  | (p,_)::xs => p ≤ cap xs.length ∧ bounded xs

private def Candidate (b s q e : ℕ) : Prop :=
  s < 2*b ∧ b*q^e < 10^21 ∧ 2*(b*q^e) < s*powerSum q e

private def represented (D : Finset ℕ) (u : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = u

private def avoids (b s q : ℕ) : Prop :=
  let E := s*(q+1)-2*(b*q)
  2 ≤ 2*b-s ∧ (106 ≤ E ∨ represented b.divisors E)

variable {strict : Bool}

private def Search (strict : Bool) (n s p r : ℕ) : Prop :=
  ∀ xs : Coordinates, xs.length = r → ∀ q e : ℕ, e = 1 →
    TailFits p (xs ++ [(q,e)]) → Candidate (n*number xs) (s*divisorSum xs) q e →
    (strict = true → bounded xs) ∧ avoids (n*number xs) (s*divisorSum xs) q

private def Power (strict : Bool) (n s p e r : ℕ) : Prop :=
  ∀ a, e ≤ a → Search strict (n*p^a) (s*powerSum p a) (p+2) r

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*powerSum q e := by
  rw [divisorSum_append]
  simp [divisorSum]

theorem close_size {n s p r : ℕ} (bound : 10^21 ≤ n*minimum p (r+1)) :
    Search strict n s p r := by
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

theorem close_high {n s p r : ℕ} (bound : 2*n ≤ s) : Search strict n s p r := by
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

private theorem impossible_low {n s p r : ℕ} (positive : 1 < p)
    (bound : s*numerator p (r+1) ≤ 2*n*denominator p (r+1)) :
    ∀ xs : Coordinates, xs.length = r → ∀ q e : ℕ, e = 1 →
    TailFits p (xs ++ [(q,e)]) → Candidate (n*number xs) (s*divisorSum xs) q e → False := by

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
  exact (not_lt_of_ge limit) excessive

theorem close_low {n s p r : ℕ} (positive : 1 < p)
    (bound : s*numerator p (r+1) ≤ 2*n*denominator p (r+1)) : Search strict n s p r := by
  intro xs count q e repeated fits candidate
  exact (impossible_low positive bound xs count q e repeated fits candidate).elim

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
    Power strict n s p e r := by
  intro a order
  exact close_high (prefix_high_mono n s p order bound)

theorem close_power_size {n s p e r : ℕ} (positive : 0 < p)
    (bound : 10^21 ≤ (n*p^e)*minimum (p+2) (r+1)) : Power strict n s p e r := by
  intro a order
  have advanced := Nat.mul_le_mul_left n (Nat.pow_le_pow_right positive order)
  exact close_size (bound.trans (Nat.mul_le_mul_right _ advanced))

theorem close_power_low {n s p e r : ℕ} (positive : 1 < p)
    (bound : s*p*numerator (p+2) (r+1) ≤ 2*n*(p-1)*denominator (p+2) (r+1)) :
    Power strict n s p e r := by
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
    (fixed : Search strict (n*p^e) (s*powerSum p e) (p+2) r)
    (higher : Power strict n s p (e+1) r) : Power strict n s p e r := by
  intro a order
  by_cases equal : a=e
  · subst a
    exact fixed
  · exact higher a (by omega)

theorem split_prime {n s p r : ℕ} (odd : Odd p) (small : p ≤ cap r)
    (skip : Search strict n s (p+2) (r+1)) (take : p.Prime → Power strict n s p 1 r) :
    Search strict n s p (r+1) := by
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
      exact ⟨fun h => ⟨by rwa [size],good.1 h⟩,good.2⟩
    · have separated : p+2 ≤ p' := by
        obtain ⟨u,hu⟩ := odd
        obtain ⟨v,hv⟩ := odd'
        omega
      exact skip ((p',a)::xs) length q e repeated ⟨separated,primeBound,prime,odd',positive,rest⟩ candidate

theorem split_jump {n s p r B : ℕ} (oddB : Odd B) (bound : 2*n*B ≤ s*(1+B))
    (after : Search strict n s (B+2) (r+1)) : Search strict n s p (r+1) := by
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


-- Since q has exponent one, the excess is congruent to σ(b) modulo
-- 2b − σ(b). A lower bound on the remainder suffices for every q.
private def fterm (n s : ℕ) : Bool := Nat.ble 106 (s%(2*n-s))

private theorem fterm_sound {n s p : ℕ} (h : fterm n s = true) : Search strict n s p 0 := by
  intro xs hxs q e he _ cand
  have : xs = [] := List.eq_nil_iff_length_eq_zero.mpr hxs
  subst xs e
  simp only [number,divisorSum,List.map_nil,List.prod_nil,Nat.mul_one] at cand ⊢
  refine ⟨fun _ => trivial,?_⟩
  let E := s*(q+1)-2*(n*q)
  have eq : s = E+(2*n-s)*q := by
    have gt := cand.2.2
    have le := Nat.mul_le_mul_right q cand.1.le
    simp only [powerSum,Nat.zero_add,pow_one,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] at gt
    dsimp [E]
    rw [Nat.sub_mul]
    simp only [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]
    omega
  have mod := Nat.le_of_ble_eq_true h
  have pos := cand.1
  have small := Nat.mod_lt s (show 0 < 2*n-s by omega)
  refine ⟨by omega,.inl ?_⟩
  calc
    106 ≤ s%(2*n-s) := mod
    _ = E%(2*n-s) := by
      conv => lhs; arg 1; rw [eq]
      exact Nat.add_mul_mod_self_left _ _ _
    _ ≤ E := Nat.mod_le _ _

private inductive State where
  | scan (n s p r : ℕ)
  | power (n s p e r : ℕ)
  deriving DecidableEq

private def State.Closed (strict : Bool) : State → Prop
  | .scan n s p r => Search strict n s p r
  | .power n s p e r => Power strict n s p e r


private def bisectOdd (test : ℕ → Bool) (start : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => start+2*lo
  | fuel+1, lo, hi =>
      if lo+1 < hi then
        let mid := (lo+hi)/2
        if test (start+2*mid) then bisectOdd test start fuel mid hi
        else bisectOdd test start fuel lo mid
      else start+2*lo

private def fprime (p : ℕ) : Bool :=
  cond (Nat.ble 1024 p) (primeTest p) (Nat.beq ((0x28220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac >>> p) % 2) 1)
private def fadv (p : ℕ) : ℕ := cond (Nat.ble 1024 p) (advance 32 p) ((encodedAdvances >>> (11*p)) % 2048)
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
private def fhigh (n s p : ℕ) : Bool := Nat.ble (2*n*p) (s*(1+p))
-- With just one base prime left, the first power nearly always suffices.
-- Check higher powers only when there is room for another copy and q.
private def powers (n s p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, e => Nat.ble (10^21) (n*p^e*p) ||
      (fterm (n*p^e) (s*powerSum p e) && powers n s p k (e+1))

private def rowPrime (p : ℕ) := cond (Nat.ble 1024 p) p (fadv p)

private def row (n s stop : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, start =>
      let p := rowPrime start
      cond (Nat.ble stop p || Nat.ble (10^21) (n*p*p)) (fsimple (.scan n s p 1))
        (Nat.beq (p%2) 1 && Nat.ble p (cap 0) && fterm (n*p) (s*(p+1)) &&
          (Nat.ble (10^21) (n*p*p*p) || powers n s p 16 2) && row n s stop k (p+2))

private def finalPair (n s p : ℕ) : Bool :=
  let d := 2*n-s
  let stop := (4*n)/d+1
  cond (fhigh n s p)
    (let x := s/d
     let h := x-(1-x%2)
     Nat.beq (h%2) 1 && fhigh n s h && row n s stop 12000 (h+2))
    (row n s stop 12000 p)

-- Each pair (d,g) certifies that the divisors of d represent all multiples
-- of 2g below 106. The missing factor 2 comes from the odd final prime.
private def blocks : List (ℕ × ℕ) :=
  [(6783, 21), (6783, 51), (8211, 21), (8211, 51), (10353, 21), (10353, 51), (9177, 21)]

private def cut (strict : Bool) (n s : ℕ) : Bool :=
  (!strict) &&
    (Nat.ble 53 (Nat.gcd n s) ||
      blocks.any (fun z => Nat.beq (n%z.1) 0 && Nat.beq (s%z.2) 0))

private def fauto (strict : Bool) : ℕ → State → Bool
  | _, .scan n s p 0 => fterm n s
  | 0, st => fsimple st
  | fuel+1, .power n s p e r => fsimple (.power n s p e r) ||
      (fauto strict fuel (.scan (n*p^e) (s*powerSum p e) (p+2) r) && fauto strict fuel (.power n s p (e+1) r))
  | fuel+1, .scan n s p (r+1) => fsimple (.scan n s p (r+1)) || cut strict n s ||
      cond (Nat.beq r 0) (finalPair n s p) (cond (fhigh n s p)
        (let high := bisectOdd (fhigh n s) p 64 0 ((Nat.sqrt ((10^21)/n)+2-p)/2+1)
         Nat.beq (high%2) 1 && (fhigh n s high && fauto strict fuel (.scan n s (high+2) (r+1))))
        (Nat.beq (p%2) 1 && Nat.ble p (cap r) && (fauto strict fuel (.scan n s (p+2) (r+1)) &&
          cond (fprime p) (fauto strict fuel (.power n s p 1 r)) true)))

set_option maxRecDepth 100000 in
private theorem bitmapChecked : (List.range 1024).all (fun p =>
    Nat.beq ((0x28220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac >>> p) % 2) 1 == primeFast p) = true := by decide +kernel

private theorem fprime_eq (p : ℕ) : fprime p = primeFast p := by
  rw [fprime]
  cases test : Nat.ble 1024 p with
  | true =>
    have large := Nat.le_of_ble_eq_true test
    simp only [cond_true,primeFast,if_neg (not_lt_of_ge large)]
  | false =>
    have small : p < 1024 := by
      by_contra! large
      rw [Nat.ble_eq_true_of_le large] at test
      exact absurd test (by simp)
    exact eq_of_beq (List.all_eq_true.mp bitmapChecked p (List.mem_range.mpr small))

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
    simp only [fmin,minimum,fadv_eq,ih]

private theorem fnum_eq (r p : ℕ) : fnum r p = numerator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [fnum,numerator,fadv_eq,ih]

private theorem fden_eq (r p : ℕ) : fden r p = denominator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [fden,denominator,fadv_eq,ih]

private theorem fsimple_sound {st : State} (verified : fsimple st = true) : st.Closed strict := by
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

private theorem odd_of_beq {p : ℕ} (h : Nat.beq (p%2) 1 = true) : Odd p :=
  Nat.odd_iff.mpr (Nat.eq_of_beq_eq_true h)

private theorem power_too_large {n s p e : ℕ} (hp : p.Prime)
    (h : 10^21 ≤ n*p^e*p) : Power strict n s p e 0 := by
  apply close_power_size hp.pos
  apply h.trans
  apply Nat.mul_le_mul_left
  change p ≤ advance 32 (p+2) * 1
  rw [Nat.mul_one]
  exact le_trans (by omega : p ≤ p+2) (advance_ge _ _)

private theorem powers_sound {n s p k e : ℕ} (hp : p.Prime) (h : powers n s p k e = true) :
    Power strict n s p e 0 := by
  induction k generalizing e with
  | zero => simp [powers] at h
  | succ k ih =>
    simp only [powers,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at h
    rcases h with size|⟨fixed,higher⟩
    · exact power_too_large hp size
    · exact split_power (fterm_sound fixed) (ih higher)

private theorem row_sound {n s stop k start : ℕ} (good : row n s stop k start = true) :
    Search strict n s start 1 := by
  induction k generalizing start with
  | zero => simp [row] at good
  | succ k ih =>
    let p := rowPrime start
    have shift (h : Search strict n s p 1) : Search strict n s start 1 := by
      intro xs len q e he fits cand
      obtain ⟨⟨t,f⟩,rfl⟩ := List.length_eq_one_iff.mp len
      have le : p ≤ t := by
        unfold p rowPrime
        cases Nat.ble 1024 start
        · rw [cond_false,fadv_eq]
          exact advance_le fits.1 fits.2.2.1 _
        · exact fits.1
      exact h [(t,f)] rfl q e he ⟨le,fits.2⟩ cand
    apply shift
    rw [row] at good
    cases early : (Nat.ble stop p || Nat.ble (10^21) (n*p*p)) with
    | true =>
      simp only [p] at early
      rw [early,cond_true] at good
      exact fsimple_sound good
    | false =>
      simp only [p] at early
      simp only [early,cond_false,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at good
      obtain ⟨⟨⟨⟨odd,small⟩,one⟩,many⟩,skip⟩ := good
      apply split_prime (odd_of_beq odd) small (ih skip)
      intro hp
      apply split_power
      · apply fterm_sound
        simpa only [powerSum,Nat.zero_add,pow_one,Nat.add_comm 1] using one
      · rcases many with no|higher
        · apply power_too_large hp
          simpa only [pow_succ,pow_zero,one_mul,Nat.mul_assoc] using no
        · exact powers_sound hp higher

private theorem finalPair_sound {n s p : ℕ} (h : finalPair n s p = true) : Search strict n s p 1 := by
  unfold finalPair at h
  cases jump : fhigh n s p with
  | false => simp only [jump,cond_false] at h; exact row_sound h
  | true =>
    simp only [jump,cond_true,Bool.and_eq_true] at h
    exact split_jump (odd_of_beq h.1.1) (Nat.le_of_ble_eq_true h.1.2) (row_sound h.2)

private def smallDs (d : ℕ) := (List.range 106).filter fun x => decide (0 < x ∧ x ∣ d)

private def blockOk (z : ℕ × ℕ) :=
  decide (2 ≤ z.2 ∧ z.2 ∣ z.1) && (List.range 106).all (fun x =>
    !(decide (2*z.2 ∣ x)) || (subsetBits (smallDs z.1)).testBit x)

set_option maxHeartbeats 0 in
private theorem blocks_ok : blocks.all blockOk = true := by decide +kernel

private theorem cut_sound {n s p r : ℕ} (h : cut strict n s = true) :
    Search strict n s p r := by
  simp only [cut,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,
    List.any_eq_true,Nat.dvd_iff_mod_eq_zero.symm] at h
  intro xs len q e he fits cand
  refine ⟨?_,?_⟩
  · intro yes
    exact absurd yes (by simp [h.1])
  have oq : Odd q := by
    have ord {a : ℕ} {ts : Coordinates} (ok : TailFits a (ts ++ [(q,e)])) : Odd q := by
      induction ts generalizing a with
      | nil => exact ok.2.2.2.1
      | cons z ts ih => exact ih ok.2.2.2.2.2
    exact ord fits
  have even : 2 ∣ q+1 := by obtain ⟨u,hu⟩ := oq; omega
  let m := n*number xs
  let v := s*divisorSum xs
  let E := v*(q+1)-2*(m*q)
  have lt : v < 2*m := cand.1
  have pos : 0 < E := by
    have gt := cand.2.2
    subst e
    simpa [E,v,m,powerSum,Nat.add_comm] using gt
  have finish (g : ℕ) (hg : 2 ≤ g) (gn : g ∣ n) (gs : g ∣ s)
      (low : E < 106 → 2*g ∣ E → represented m.divisors E) : avoids m v q := by
    have gm : g ∣ m := dvd_mul_of_dvd_left gn _
    have gv : g ∣ v := dvd_mul_of_dvd_left gs _
    have diff := Nat.dvd_sub (dvd_mul_of_dvd_right gm 2) gv
    refine ⟨hg.trans (Nat.le_of_dvd (Nat.sub_pos_of_lt lt) diff),?_⟩
    rcases le_or_gt 106 E with hi|lo
    · exact .inl hi
    · apply Or.inr
      apply low lo
      apply Nat.dvd_sub
      · rw [Nat.mul_comm v]; exact Nat.mul_dvd_mul even gv
      · exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_left gm _)
  rcases h.2 with big|⟨⟨d,g⟩,mem,dn,gs⟩
  · apply finish (Nat.gcd n s) (by omega) (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
    intro lo dvd
    have := Nat.le_of_dvd pos dvd
    omega
  · have ok := List.all_eq_true.mp blocks_ok (d,g) mem
    simp only [blockOk,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    apply finish g ok.1.1 (ok.1.2.trans dn) gs
    intro lo dvd
    have bit := ok.2 E (List.mem_range.mpr lo)
    simp only [dvd,decide_true,Bool.not_true,Bool.false_or] at bit
    have nd : (smallDs d).Nodup := List.nodup_range.filter _
    obtain ⟨S,sub,sum⟩ := testBit_subsetBits nd bit
    refine ⟨S,?_,sum⟩
    intro x hx
    have xd := List.mem_toFinset.mp (sub hx)
    simp only [smallDs,List.mem_filter,decide_eq_true_eq] at xd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (xd.2.2.trans dn) _,by omega⟩

private theorem fauto_sound {fuel : ℕ} {st : State} (verified : fauto strict fuel st = true) : st.Closed strict := by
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
        rcases verified with (simple | early) | branch
        · exact fsimple_sound simple
        · exact cut_sound early
        · by_cases last : r = 0
          · subst r
            exact finalPair_sound (by simpa only [show Nat.beq 0 0 = true from rfl,cond_true] using branch)
          have larger : Nat.beq r 0 = false := by cases r <;> first | contradiction | rfl
          rw [larger,cond_false] at branch
          cases upper : fhigh n s p with
          | true =>
            simp only [upper,cond_true,Bool.and_eq_true] at branch
            exact split_jump (odd_of_beq branch.1) (Nat.le_of_ble_eq_true branch.2.1) (ih branch.2.2)
          | false =>
            simp only [upper,cond_false,Bool.and_eq_true] at branch
            apply split_prime (odd_of_beq branch.1.1) (Nat.le_of_ble_eq_true branch.1.2) (ih branch.2.1)
            intro prime
            have isPrime : fprime p = true := (fprime_eq p).trans ((primeFast_true p).mpr prime)
            exact ih (by simpa only [isPrime,cond_true] using branch.2.2)



private def Checked (r : ℕ) := ∀ u : ℕ, 1 ≤ u →
  Search (decide (r ≤ 6)) (3*7^u) (4*powerSum 7 u) 17 r

private theorem tooMany {r a u : ℕ} (le : a ≤ u) (big : 10^21 ≤ 3*7^a*minimum 17 (r+1)) :
    Search (decide (r ≤ 6)) (3*7^u) (4*powerSum 7 u) 17 r := by
  exact close_size (big.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked5 : Checked 5 := by
  intro u hu
  by_cases large : 15 ≤ u
  · exact tooMany large (by decide +kernel)
  interval_cases u
  ·
    have h0 := @fauto_sound true 2000 (.scan 21 32 17 5) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 147 228 17 5) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 1029 1600 17 5) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 7203 11204 17 5) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 50421 78432 17 5) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 352947 549028 17 5) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 2470629 3843200 17 5) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 17294403 26902404 17 5) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 121060821 188316832 17 5) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 847425747 1318217828 17 5) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 5931980229 9227524800 17 5) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 41523861603 64592673604 17 5) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 290667031221 452148715232 17 5) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 2034669218547 3165041006628 17 5) (by decide +kernel)
    exact h0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked6 : Checked 6 := by
  intro u hu
  by_cases large : 13 ≤ u
  · exact tooMany large (by decide +kernel)
  interval_cases u
  ·
    have h0 := @fauto_sound true 2000 (.scan 21 32 17 6) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 47481 82080 21 4) (by decide +kernel)
    have h1 := @fauto_sound true 2000 (.power 2499 4104 19 2 4) (by decide +kernel)
    have h2 := @fauto_sound true 2000 (.scan 2499 4104 21 5) (by decide +kernel)
    have h3 := @fauto_sound true 2000 (.scan 807177 1399920 21 4) (by decide +kernel)
    have h4 := @fauto_sound true 2000 (.power 42483 69996 19 2 4) (by decide +kernel)
    have h5 := @fauto_sound true 2000 (.scan 42483 69996 21 5) (by decide +kernel)
    have h6 := @fauto_sound true 2000 (.scan 722211 1190160 19 5) (by decide +kernel)
    have h7 := @fauto_sound true 2000 (.power 147 228 17 4 5) (by decide +kernel)
    have h8 := @fauto_sound true 2000 (.scan 147 228 19 6) (by decide +kernel)
    exact (split_prime (by decide) (by decide) h8 (fun _ => (split_power (split_prime (by decide) (by decide) h2 (fun _ => (split_power h0 h1))) (split_power (split_prime (by decide) (by decide) h5 (fun _ => (split_power h3 h4))) (split_power h6 h7)))))
  ·
    have h0 := @fauto_sound true 2000 (.scan 332367 576000 21 4) (by decide +kernel)
    have h1 := @fauto_sound true 2000 (.power 17493 28800 19 2 4) (by decide +kernel)
    have h2 := @fauto_sound true 2000 (.scan 17493 28800 21 5) (by decide +kernel)
    have h3 := @fauto_sound true 2000 (.scan 297381 491200 19 5) (by decide +kernel)
    have h4 := @fauto_sound true 2000 (.power 1029 1600 17 3 5) (by decide +kernel)
    have h5 := @fauto_sound true 2000 (.scan 1029 1600 19 6) (by decide +kernel)
    exact (split_prime (by decide) (by decide) h5 (fun _ => (split_power (split_prime (by decide) (by decide) h2 (fun _ => (split_power h0 h1))) (split_power h3 h4))))
  ·
    have h0 := @fauto_sound true 2000 (.scan 122451 201672 19 5) (by decide +kernel)
    have h1 := @fauto_sound true 2000 (.scan 2081667 3439628 19 5) (by decide +kernel)
    have h2 := @fauto_sound true 2000 (.power 7203 11204 17 3 5) (by decide +kernel)
    have h3 := @fauto_sound true 2000 (.scan 7203 11204 19 6) (by decide +kernel)
    exact (split_prime (by decide) (by decide) h3 (fun _ => (split_power h0 (split_power h1 h2))))
  ·
    have h0 := @fauto_sound true 2000 (.scan 857157 1411776 19 5) (by decide +kernel)
    have h1 := @fauto_sound true 2000 (.power 50421 78432 17 2 5) (by decide +kernel)
    have h2 := @fauto_sound true 2000 (.scan 50421 78432 19 6) (by decide +kernel)
    exact (split_prime (by decide) (by decide) h2 (fun _ => (split_power h0 h1)))
  ·
    have h0 := @fauto_sound true 2000 (.scan 352947 549028 17 6) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 2470629 3843200 17 6) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 17294403 26902404 17 6) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 121060821 188316832 17 6) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 847425747 1318217828 17 6) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 5931980229 9227524800 17 6) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound true 2000 (.scan 41523861603 64592673604 17 6) (by decide +kernel)
    exact h0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked7 : Checked 7 := by
  intro u hu
  by_cases large : 11 ≤ u
  · exact tooMany large (by decide +kernel)
  interval_cases u
  ·
    have h0 := @fauto_sound false 2000 (.scan 6783 11520 21 5) (by decide +kernel)
    have h1 := @fauto_sound false 2000 (.power 357 576 19 2 5) (by decide +kernel)
    have h2 := @fauto_sound false 2000 (.scan 357 576 21 6) (by decide +kernel)
    have h3 := @fauto_sound false 2000 (.scan 115311 196480 21 5) (by decide +kernel)
    have h4 := @fauto_sound false 2000 (.power 6069 9824 19 2 5) (by decide +kernel)
    have h5 := @fauto_sound false 2000 (.scan 6069 9824 21 6) (by decide +kernel)
    have h6 := @fauto_sound false 2000 (.power 21 32 17 3 6) (by decide +kernel)
    have h7 := @fauto_sound false 2000 (.scan 21 32 19 7) (by decide +kernel)
    exact (split_prime (by decide) (by decide) h7 (fun _ => (split_power (split_prime (by decide) (by decide) h2 (fun _ => (split_power h0 h1))) (split_power (split_prime (by decide) (by decide) h5 (fun _ => (split_power h3 h4))) h6))))
  ·
    have h0 := @fauto_sound false 2000 (.scan 147 228 17 7) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound false 2000 (.power 7644441 13824000 29 1 3) (by decide +kernel)
    have h1 := @fauto_sound false 2000 (.scan 7644441 13824000 31 4) (by decide +kernel)
    have h2 := @fauto_sound false 2000 (.power 332367 576000 23 2 4) (by decide +kernel)
    have h3 := @fauto_sound false 2000 (.scan 332367 576000 25 5) (by decide +kernel)
    have h4 := @fauto_sound false 2000 (.power 6314973 10972800 23 1 4) (by decide +kernel)
    have h5 := @fauto_sound false 2000 (.scan 6314973 10972800 25 5) (by decide +kernel)
    have h6 := @fauto_sound false 2000 (.power 17493 28800 19 3 5) (by decide +kernel)
    have h7 := @fauto_sound false 2000 (.scan 17493 28800 21 6) (by decide +kernel)
    have h8 := @fauto_sound false 2000 (.scan 129955497 235776000 25 4) (by decide +kernel)
    have h9 := @fauto_sound false 2000 (.power 5650239 9824000 23 2 4) (by decide +kernel)
    have h10 := @fauto_sound false 2000 (.scan 5650239 9824000 25 5) (by decide +kernel)
    have h11 := @fauto_sound false 2000 (.scan 107354541 187147200 21 5) (by decide +kernel)
    have h12 := @fauto_sound false 2000 (.power 297381 491200 19 3 5) (by decide +kernel)
    have h13 := @fauto_sound false 2000 (.scan 297381 491200 21 6) (by decide +kernel)
    have h14 := @fauto_sound false 2000 (.power 1029 1600 17 3 6) (by decide +kernel)
    have h15 := @fauto_sound false 2000 (.scan 1029 1600 19 7) (by decide +kernel)
    exact (split_prime (by decide) (by decide) h15 (fun _ => (split_power (split_prime (by decide) (by decide) h7 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h3 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h1 (fun _ => h0)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h2))) (by intro h; exact absurd h (by decide))) (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h5 (fun _ => h4)) (by intro h; exact absurd h (by decide))) h6)))) (split_power (split_prime (by decide) (by decide) h13 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h10 (fun _ => (split_power h8 h9))) (by intro h; exact absurd h (by decide))) (split_power h11 h12)))) h14))))
  ·
    have h0 := @fauto_sound false 2000 (.scan 53511087 96802560 25 4) (by decide +kernel)
    have h1 := @fauto_sound false 2000 (.power 2326569 4033440 23 2 4) (by decide +kernel)
    have h2 := @fauto_sound false 2000 (.scan 2326569 4033440 25 5) (by decide +kernel)
    have h3 := @fauto_sound false 2000 (.scan 44204811 76837032 21 5) (by decide +kernel)
    have h4 := @fauto_sound false 2000 (.power 122451 201672 19 3 5) (by decide +kernel)
    have h5 := @fauto_sound false 2000 (.scan 122451 201672 21 6) (by decide +kernel)
    have h6 := @fauto_sound false 2000 (.scan 39551673 68792560 21 5) (by decide +kernel)
    have h7 := @fauto_sound false 2000 (.power 2081667 3439628 19 2 5) (by decide +kernel)
    have h8 := @fauto_sound false 2000 (.scan 2081667 3439628 21 6) (by decide +kernel)
    have h9 := @fauto_sound false 2000 (.power 7203 11204 17 3 6) (by decide +kernel)
    have h10 := @fauto_sound false 2000 (.scan 7203 11204 19 7) (by decide +kernel)
    exact (split_prime (by decide) (by decide) h10 (fun _ => (split_power (split_prime (by decide) (by decide) h5 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h2 (fun _ => (split_power h0 h1))) (by intro h; exact absurd h (by decide))) (split_power h3 h4)))) (split_power (split_prime (by decide) (by decide) h8 (fun _ => (split_power h6 h7))) h9))))
  ·
    have h0 := @fauto_sound false 2000 (.scan 50421 78432 17 7) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound false 2000 (.scan 352947 549028 17 7) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound false 2000 (.scan 2470629 3843200 17 7) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound false 2000 (.scan 17294403 26902404 17 7) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound false 2000 (.scan 121060821 188316832 17 7) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound false 2000 (.scan 847425747 1318217828 17 7) (by decide +kernel)
    exact h0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked8 : Checked 8 := by
  intro u hu
  by_cases large : 9 ≤ u
  · exact tooMany large (by decide +kernel)
  interval_cases u
  ·
    have h0 := @fauto_sound false 2000 (.power 4524261 8294400 31 1 3) (by decide +kernel)
    have h1 := @fauto_sound false 2000 (.scan 4524261 8294400 33 4) (by decide +kernel)
    have h2 := @fauto_sound false 2000 (.scan 131203569 240814080 31 4) (by decide +kernel)
    have h3 := @fauto_sound false 2000 (.power 156009 276480 29 3 4) (by decide +kernel)
    have h4 := @fauto_sound false 2000 (.scan 156009 276480 31 5) (by decide +kernel)
    have h5 := @fauto_sound false 2000 (.power 6783 11520 23 2 5) (by decide +kernel)
    have h6 := @fauto_sound false 2000 (.scan 6783 11520 25 6) (by decide +kernel)
    have h7 := @fauto_sound false 2000 (.scan 85960959 158008320 31 4) (by decide +kernel)
    have h8 := @fauto_sound false 2000 (.power 2964171 5266944 29 2 4) (by decide +kernel)
    have h9 := @fauto_sound false 2000 (.scan 2964171 5266944 31 5) (by decide +kernel)
    have h10 := @fauto_sound false 2000 (.power 128877 219456 23 2 5) (by decide +kernel)
    have h11 := @fauto_sound false 2000 (.scan 128877 219456 25 6) (by decide +kernel)
    have h12 := @fauto_sound false 2000 (.scan 2448663 4170240 21 6) (by decide +kernel)
    have h13 := @fauto_sound false 2000 (.power 357 576 19 4 6) (by decide +kernel)
    have h14 := @fauto_sound false 2000 (.scan 357 576 21 7) (by decide +kernel)
    have h15 := @fauto_sound false 2000 (.scan 76912437 141465600 31 4) (by decide +kernel)
    have h16 := @fauto_sound false 2000 (.power 2652153 4715520 29 2 4) (by decide +kernel)
    have h17 := @fauto_sound false 2000 (.scan 2652153 4715520 31 5) (by decide +kernel)
    have h18 := @fauto_sound false 2000 (.power 115311 196480 23 2 5) (by decide +kernel)
    have h19 := @fauto_sound false 2000 (.scan 115311 196480 25 6) (by decide +kernel)
    have h20 := @fauto_sound false 2000 (.power 50390907 89830656 29 1 4) (by decide +kernel)
    have h21 := @fauto_sound false 2000 (.scan 50390907 89830656 31 5) (by decide +kernel)
    have h22 := @fauto_sound false 2000 (.power 2190909 3742944 23 2 5) (by decide +kernel)
    have h23 := @fauto_sound false 2000 (.scan 2190909 3742944 25 6) (by decide +kernel)
    have h24 := @fauto_sound false 2000 (.power 6069 9824 19 3 6) (by decide +kernel)
    have h25 := @fauto_sound false 2000 (.scan 6069 9824 21 7) (by decide +kernel)
    have h26 := @fauto_sound false 2000 (.scan 103173 167040 19 7) (by decide +kernel)
    have h27 := @fauto_sound false 2000 (.power 21 32 17 4 7) (by decide +kernel)
    have h28 := @fauto_sound false 2000 (.scan 21 32 19 8) (by decide +kernel)
    exact (split_prime (by decide) (by decide) h28 (fun _ => (split_power (split_prime (by decide) (by decide) h14 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h6 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h4 (fun _ => (split_power (split_prime (by decide) (by decide) h1 (fun _ => h0)) (split_power h2 h3)))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h5))) (by intro h; exact absurd h (by decide))) (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h11 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h9 (fun _ => (split_power h7 h8))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h10))) (by intro h; exact absurd h (by decide))) (split_power h12 h13))))) (split_power (split_prime (by decide) (by decide) h25 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h19 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h17 (fun _ => (split_power h15 h16))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h18))) (by intro h; exact absurd h (by decide))) (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h23 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h21 (fun _ => h20)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h22))) (by intro h; exact absurd h (by decide))) h24)))) (split_power h26 h27)))))
  ·
    have h0 := @fauto_sound false 2000 (.power 2499 4104 19 1 6) (by decide +kernel)
    have h1 := @fauto_sound false 2000 (.power 57477 98496 29 1 5) (by decide +kernel)
    have h2 := @fauto_sound false 2000 (.scan 57477 98496 31 6) (by decide +kernel)
    have h3 := @fauto_sound false 2000 (.power 2499 4104 23 2 6) (by decide +kernel)
    have h4 := @fauto_sound false 2000 (.scan 2499 4104 25 7) (by decide +kernel)
    have h5 := @fauto_sound false 2000 (.scan 42483 69996 19 7) (by decide +kernel)
    have h6 := @fauto_sound false 2000 (.power 147 228 17 3 7) (by decide +kernel)
    have h7 := @fauto_sound false 2000 (.scan 147 228 19 8) (by decide +kernel)
    exact (split_prime (by decide) (by decide) h7 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h4 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h2 (fun _ => h1)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h3))) (by intro h; exact absurd h (by decide))) (fun _ => h0)) (split_power h5 h6))))
  ·
    have h0 := @fauto_sound false 2000 (.power 6872352459 13271040000 37 1 2) (by decide +kernel)
    have h1 := @fauto_sound false 2000 (.power 6872352459 13271040000 41 1 2) (by decide +kernel)
    have h2 := @fauto_sound false 2000 (.power 6872352459 13271040000 43 1 2) (by decide +kernel)
    have h3 := @fauto_sound false 2000 (.power 6872352459 13271040000 47 1 2) (by decide +kernel)
    have h4 := @fauto_sound false 2000 (.scan 6872352459 13271040000 49 3) (by decide +kernel)
    have h5 := @fauto_sound false 2000 (.power 221688789 414720000 31 2 3) (by decide +kernel)
    have h6 := @fauto_sound false 2000 (.power 221688789 414720000 37 1 3) (by decide +kernel)
    have h7 := @fauto_sound false 2000 (.power 221688789 414720000 41 1 3) (by decide +kernel)
    have h8 := @fauto_sound false 2000 (.power 221688789 414720000 43 1 3) (by decide +kernel)
    have h9 := @fauto_sound false 2000 (.scan 221688789 414720000 45 4) (by decide +kernel)
    have h10 := @fauto_sound false 2000 (.power 6428974881 12040704000 31 1 3) (by decide +kernel)
    have h11 := @fauto_sound false 2000 (.scan 6428974881 12040704000 33 4) (by decide +kernel)
    have h12 := @fauto_sound false 2000 (.power 7644441 13824000 29 3 4) (by decide +kernel)
    have h13 := @fauto_sound false 2000 (.scan 236977671 442368000 33 4) (by decide +kernel)
    have h14 := @fauto_sound false 2000 (.power 7644441 13824000 31 2 4) (by decide +kernel)
    have h15 := @fauto_sound false 2000 (.scan 7644441 13824000 33 5) (by decide +kernel)
    have h16 := @fauto_sound false 2000 (.power 332367 576000 23 2 5) (by decide +kernel)
    have h17 := @fauto_sound false 2000 (.scan 9638643 17280000 31 5) (by decide +kernel)
    have h18 := @fauto_sound false 2000 (.power 332367 576000 29 2 5) (by decide +kernel)
    have h19 := @fauto_sound false 2000 (.scan 332367 576000 31 6) (by decide +kernel)
    have h20 := @fauto_sound false 2000 (.power 4212086991 7900416000 31 1 3) (by decide +kernel)
    have h21 := @fauto_sound false 2000 (.power 4212086991 7900416000 37 1 3) (by decide +kernel)
    have h22 := @fauto_sound false 2000 (.power 4212086991 7900416000 41 1 3) (by decide +kernel)
    have h23 := @fauto_sound false 2000 (.scan 4212086991 7900416000 43 4) (by decide +kernel)
    have h24 := @fauto_sound false 2000 (.power 145244379 263347200 29 2 4) (by decide +kernel)
    have h25 := @fauto_sound false 2000 (.scan 4502575749 8427110400 33 4) (by decide +kernel)
    have h26 := @fauto_sound false 2000 (.power 145244379 263347200 31 2 4) (by decide +kernel)
    have h27 := @fauto_sound false 2000 (.scan 145244379 263347200 33 5) (by decide +kernel)
    have h28 := @fauto_sound false 2000 (.power 6314973 10972800 23 2 5) (by decide +kernel)
    have h29 := @fauto_sound false 2000 (.scan 6314973 10972800 25 6) (by decide +kernel)
    have h30 := @fauto_sound false 2000 (.power 119984487 208512000 23 1 5) (by decide +kernel)
    have h31 := @fauto_sound false 2000 (.scan 119984487 208512000 25 6) (by decide +kernel)
    have h32 := @fauto_sound false 2000 (.power 17493 28800 19 4 6) (by decide +kernel)
    have h33 := @fauto_sound false 2000 (.scan 402339 691200 25 6) (by decide +kernel)
    have h34 := @fauto_sound false 2000 (.power 17493 28800 23 2 6) (by decide +kernel)
    have h35 := @fauto_sound false 2000 (.scan 17493 28800 25 7) (by decide +kernel)
    have h36 := @fauto_sound false 2000 (.scan 116829991803 226344960000 33 3) (by decide +kernel)
    have h37 := @fauto_sound false 2000 (.power 3768709413 7073280000 31 2 3) (by decide +kernel)
    have h38 := @fauto_sound false 2000 (.power 3768709413 7073280000 37 1 3) (by decide +kernel)
    have h39 := @fauto_sound false 2000 (.power 3768709413 7073280000 41 1 3) (by decide +kernel)
    have h40 := @fauto_sound false 2000 (.power 3768709413 7073280000 43 1 3) (by decide +kernel)
    have h41 := @fauto_sound false 2000 (.scan 3768709413 7073280000 45 4) (by decide +kernel)
    have h42 := @fauto_sound false 2000 (.power 129955497 235776000 29 2 4) (by decide +kernel)
    have h43 := @fauto_sound false 2000 (.scan 4028620407 7544832000 33 4) (by decide +kernel)
    have h44 := @fauto_sound false 2000 (.power 129955497 235776000 31 2 4) (by decide +kernel)
    have h45 := @fauto_sound false 2000 (.scan 129955497 235776000 33 5) (by decide +kernel)
    have h46 := @fauto_sound false 2000 (.power 5650239 9824000 23 2 5) (by decide +kernel)
    have h47 := @fauto_sound false 2000 (.scan 5650239 9824000 25 6) (by decide +kernel)
    have h48 := @fauto_sound false 2000 (.power 2469154443 4491532800 29 1 4) (by decide +kernel)
    have h49 := @fauto_sound false 2000 (.scan 2469154443 4491532800 31 5) (by decide +kernel)
    have h50 := @fauto_sound false 2000 (.power 107354541 187147200 23 2 5) (by decide +kernel)
    have h51 := @fauto_sound false 2000 (.scan 107354541 187147200 25 6) (by decide +kernel)
    have h52 := @fauto_sound false 2000 (.power 297381 491200 19 3 6) (by decide +kernel)
    have h53 := @fauto_sound false 2000 (.scan 297381 491200 21 7) (by decide +kernel)
    have h54 := @fauto_sound false 2000 (.power 1029 1600 17 3 7) (by decide +kernel)
    have h55 := @fauto_sound false 2000 (.scan 1029 1600 19 8) (by decide +kernel)
    exact (split_prime (by decide) (by decide) h55 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h35 (fun _ => (split_power h33 h34))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h19 (fun _ => (split_power h17 h18))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h15 (fun _ => (split_power h13 h14))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h9 (fun _ => h8)) (fun _ => h7)) (by intro h; exact absurd h (by decide))) (fun _ => h6)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h4 (fun _ => h3)) (by intro h; exact absurd h (by decide))) (fun _ => h2)) (fun _ => h1)) (by intro h; exact absurd h (by decide))) (fun _ => h0)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h5))) (split_power (split_prime (by decide) (by decide) h11 (fun _ => h10)) h12)))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h16))) (by intro h; exact absurd h (by decide))) (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h29 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h27 (fun _ => (split_power h25 h26))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h23 (fun _ => h22)) (by intro h; exact absurd h (by decide))) (fun _ => h21)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => h20)) h24))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h28))) (by intro h; exact absurd h (by decide))) (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h31 (fun _ => h30)) (by intro h; exact absurd h (by decide))) h32))))) (split_power (split_prime (by decide) (by decide) h53 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h47 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h45 (fun _ => (split_power h43 h44))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h41 (fun _ => h40)) (fun _ => h39)) (by intro h; exact absurd h (by decide))) (fun _ => h38)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power h36 h37))) h42))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h46))) (by intro h; exact absurd h (by decide))) (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h51 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h49 (fun _ => h48)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h50))) (by intro h; exact absurd h (by decide))) h52)))) h54))))
  ·
    have h0 := @fauto_sound false 2000 (.scan 48106467213 92930457600 33 3) (by decide +kernel)
    have h1 := @fauto_sound false 2000 (.power 1551821523 2904076800 31 2 3) (by decide +kernel)
    have h2 := @fauto_sound false 2000 (.power 1551821523 2904076800 37 1 3) (by decide +kernel)
    have h3 := @fauto_sound false 2000 (.power 1551821523 2904076800 41 1 3) (by decide +kernel)
    have h4 := @fauto_sound false 2000 (.scan 1551821523 2904076800 43 4) (by decide +kernel)
    have h5 := @fauto_sound false 2000 (.power 53511087 96802560 29 2 4) (by decide +kernel)
    have h6 := @fauto_sound false 2000 (.power 53511087 96802560 31 1 4) (by decide +kernel)
    have h7 := @fauto_sound false 2000 (.scan 53511087 96802560 33 5) (by decide +kernel)
    have h8 := @fauto_sound false 2000 (.power 2326569 4033440 23 2 5) (by decide +kernel)
    have h9 := @fauto_sound false 2000 (.scan 2326569 4033440 25 6) (by decide +kernel)
    have h10 := @fauto_sound false 2000 (.power 1016710653 1844088768 29 1 4) (by decide +kernel)
    have h11 := @fauto_sound false 2000 (.scan 1016710653 1844088768 31 5) (by decide +kernel)
    have h12 := @fauto_sound false 2000 (.power 44204811 76837032 23 2 5) (by decide +kernel)
    have h13 := @fauto_sound false 2000 (.scan 44204811 76837032 25 6) (by decide +kernel)
    have h14 := @fauto_sound false 2000 (.power 122451 201672 19 3 6) (by decide +kernel)
    have h15 := @fauto_sound false 2000 (.scan 122451 201672 21 7) (by decide +kernel)
    have h16 := @fauto_sound false 2000 (.power 26380965891 49530643200 31 1 3) (by decide +kernel)
    have h17 := @fauto_sound false 2000 (.scan 26380965891 49530643200 33 4) (by decide +kernel)
    have h18 := @fauto_sound false 2000 (.power 909688479 1651021440 29 2 4) (by decide +kernel)
    have h19 := @fauto_sound false 2000 (.scan 909688479 1651021440 31 5) (by decide +kernel)
    have h20 := @fauto_sound false 2000 (.power 39551673 68792560 23 2 5) (by decide +kernel)
    have h21 := @fauto_sound false 2000 (.scan 39551673 68792560 25 6) (by decide +kernel)
    have h22 := @fauto_sound false 2000 (.power 2081667 3439628 19 2 6) (by decide +kernel)
    have h23 := @fauto_sound false 2000 (.scan 2081667 3439628 21 7) (by decide +kernel)
    have h24 := @fauto_sound false 2000 (.power 7203 11204 17 3 7) (by decide +kernel)
    have h25 := @fauto_sound false 2000 (.scan 7203 11204 19 8) (by decide +kernel)
    exact (split_prime (by decide) (by decide) h25 (fun _ => (split_power (split_prime (by decide) (by decide) h15 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h9 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h7 (fun _ => h6)) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h4 (fun _ => h3)) (by intro h; exact absurd h (by decide))) (fun _ => h2)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power h0 h1))) h5))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h8))) (by intro h; exact absurd h (by decide))) (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h13 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h11 (fun _ => h10)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h12))) (by intro h; exact absurd h (by decide))) h14)))) (split_power (split_prime (by decide) (by decide) h23 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h21 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h19 (fun _ => (split_power (split_prime (by decide) (by decide) h17 (fun _ => h16)) h18))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h20))) (by intro h; exact absurd h (by decide))) h22))) h24))))
  ·
    have h0 := @fauto_sound false 2000 (.scan 50421 78432 17 8) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound false 2000 (.scan 352947 549028 17 8) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound false 2000 (.scan 2470629 3843200 17 8) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound false 2000 (.scan 17294403 26902404 17 8) (by decide +kernel)
    exact h0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked9 : Checked 9 := by
  intro u hu
  by_cases large : 7 ≤ u
  · exact tooMany large (by decide +kernel)
  interval_cases u
  ·
    have h0 := @fauto_sound false 2000 (.power 140252091 265420800 37 1 3) (by decide +kernel)
    have h1 := @fauto_sound false 2000 (.power 140252091 265420800 41 1 3) (by decide +kernel)
    have h2 := @fauto_sound false 2000 (.power 6030839913 11678515200 47 1 2) (by decide +kernel)
    have h3 := @fauto_sound false 2000 (.power 6030839913 11678515200 53 1 2) (by decide +kernel)
    have h4 := @fauto_sound false 2000 (.scan 6030839913 11678515200 55 3) (by decide +kernel)
    have h5 := @fauto_sound false 2000 (.power 140252091 265420800 43 2 3) (by decide +kernel)
    have h6 := @fauto_sound false 2000 (.scan 6591848277 12740198400 49 3) (by decide +kernel)
    have h7 := @fauto_sound false 2000 (.power 140252091 265420800 47 2 3) (by decide +kernel)
    have h8 := @fauto_sound false 2000 (.scan 140252091 265420800 49 4) (by decide +kernel)
    have h9 := @fauto_sound false 2000 (.power 4347814821 8236339200 37 1 3) (by decide +kernel)
    have h10 := @fauto_sound false 2000 (.power 4347814821 8236339200 41 1 3) (by decide +kernel)
    have h11 := @fauto_sound false 2000 (.power 4347814821 8236339200 43 1 3) (by decide +kernel)
    have h12 := @fauto_sound false 2000 (.scan 4347814821 8236339200 45 4) (by decide +kernel)
    have h13 := @fauto_sound false 2000 (.power 4524261 8294400 31 3 4) (by decide +kernel)
    have h14 := @fauto_sound false 2000 (.power 4524261 8294400 37 1 4) (by decide +kernel)
    have h15 := @fauto_sound false 2000 (.power 4524261 8294400 41 1 4) (by decide +kernel)
    have h16 := @fauto_sound false 2000 (.scan 194543223 364953600 45 4) (by decide +kernel)
    have h17 := @fauto_sound false 2000 (.power 4524261 8294400 43 2 4) (by decide +kernel)
    have h18 := @fauto_sound false 2000 (.scan 4524261 8294400 45 5) (by decide +kernel)
    have h19 := @fauto_sound false 2000 (.power 4067310639 7706050560 37 1 3) (by decide +kernel)
    have h20 := @fauto_sound false 2000 (.power 4067310639 7706050560 41 1 3) (by decide +kernel)
    have h21 := @fauto_sound false 2000 (.power 4067310639 7706050560 43 1 3) (by decide +kernel)
    have h22 := @fauto_sound false 2000 (.scan 4067310639 7706050560 45 4) (by decide +kernel)
    have h23 := @fauto_sound false 2000 (.power 131203569 240814080 31 2 4) (by decide +kernel)
    have h24 := @fauto_sound false 2000 (.power 131203569 240814080 37 1 4) (by decide +kernel)
    have h25 := @fauto_sound false 2000 (.power 131203569 240814080 41 1 4) (by decide +kernel)
    have h26 := @fauto_sound false 2000 (.scan 131203569 240814080 43 5) (by decide +kernel)
    have h27 := @fauto_sound false 2000 (.power 156009 276480 29 3 5) (by decide +kernel)
    have h28 := @fauto_sound false 2000 (.power 4836279 8847360 37 1 4) (by decide +kernel)
    have h29 := @fauto_sound false 2000 (.power 4836279 8847360 41 1 4) (by decide +kernel)
    have h30 := @fauto_sound false 2000 (.scan 4836279 8847360 43 5) (by decide +kernel)
    have h31 := @fauto_sound false 2000 (.power 156009 276480 31 2 5) (by decide +kernel)
    have h32 := @fauto_sound false 2000 (.scan 156009 276480 33 6) (by decide +kernel)
    have h33 := @fauto_sound false 2000 (.power 6783 11520 23 2 6) (by decide +kernel)
    have h34 := @fauto_sound false 2000 (.scan 196707 345600 31 6) (by decide +kernel)
    have h35 := @fauto_sound false 2000 (.power 6783 11520 29 2 6) (by decide +kernel)
    have h36 := @fauto_sound false 2000 (.scan 6783 11520 31 7) (by decide +kernel)
    have h37 := @fauto_sound false 2000 (.power 2664789729 5056266240 37 1 3) (by decide +kernel)
    have h38 := @fauto_sound false 2000 (.power 2664789729 5056266240 41 1 3) (by decide +kernel)
    have h39 := @fauto_sound false 2000 (.power 2664789729 5056266240 43 1 3) (by decide +kernel)
    have h40 := @fauto_sound false 2000 (.power 2664789729 5056266240 47 1 3) (by decide +kernel)
    have h41 := @fauto_sound false 2000 (.scan 2664789729 5056266240 49 4) (by decide +kernel)
    have h42 := @fauto_sound false 2000 (.power 85960959 158008320 31 2 4) (by decide +kernel)
    have h43 := @fauto_sound false 2000 (.power 85960959 158008320 37 1 4) (by decide +kernel)
    have h44 := @fauto_sound false 2000 (.power 85960959 158008320 41 1 4) (by decide +kernel)
    have h45 := @fauto_sound false 2000 (.power 85960959 158008320 43 1 4) (by decide +kernel)
    have h46 := @fauto_sound false 2000 (.scan 85960959 158008320 45 5) (by decide +kernel)
    have h47 := @fauto_sound false 2000 (.power 2492867811 4587508224 31 1 4) (by decide +kernel)
    have h48 := @fauto_sound false 2000 (.scan 2492867811 4587508224 33 5) (by decide +kernel)
    have h49 := @fauto_sound false 2000 (.power 2964171 5266944 29 3 5) (by decide +kernel)
    have h50 := @fauto_sound false 2000 (.power 91889301 168542208 37 1 4) (by decide +kernel)
    have h51 := @fauto_sound false 2000 (.power 91889301 168542208 41 1 4) (by decide +kernel)
    have h52 := @fauto_sound false 2000 (.scan 91889301 168542208 43 5) (by decide +kernel)
    have h53 := @fauto_sound false 2000 (.power 2964171 5266944 31 2 5) (by decide +kernel)
    have h54 := @fauto_sound false 2000 (.scan 2964171 5266944 33 6) (by decide +kernel)
    have h55 := @fauto_sound false 2000 (.power 128877 219456 23 2 6) (by decide +kernel)
    have h56 := @fauto_sound false 2000 (.scan 128877 219456 25 7) (by decide +kernel)
    have h57 := @fauto_sound false 2000 (.power 1633258221 3002572800 31 1 4) (by decide +kernel)
    have h58 := @fauto_sound false 2000 (.scan 1633258221 3002572800 33 5) (by decide +kernel)
    have h59 := @fauto_sound false 2000 (.power 56319249 100085760 29 2 5) (by decide +kernel)
    have h60 := @fauto_sound false 2000 (.scan 56319249 100085760 31 6) (by decide +kernel)
    have h61 := @fauto_sound false 2000 (.power 2448663 4170240 23 2 6) (by decide +kernel)
    have h62 := @fauto_sound false 2000 (.scan 2448663 4170240 25 7) (by decide +kernel)
    have h63 := @fauto_sound false 2000 (.power 357 576 19 4 7) (by decide +kernel)
    have h64 := @fauto_sound false 2000 (.scan 238119 414720 31 6) (by decide +kernel)
    have h65 := @fauto_sound false 2000 (.power 8211 13824 29 2 6) (by decide +kernel)
    have h66 := @fauto_sound false 2000 (.scan 8211 13824 31 7) (by decide +kernel)
    have h67 := @fauto_sound false 2000 (.power 357 576 23 2 7) (by decide +kernel)
    have h68 := @fauto_sound false 2000 (.scan 357 576 25 8) (by decide +kernel)
    have h69 := @fauto_sound false 2000 (.power 2384285547 4526899200 37 1 3) (by decide +kernel)
    have h70 := @fauto_sound false 2000 (.power 2384285547 4526899200 41 1 3) (by decide +kernel)
    have h71 := @fauto_sound false 2000 (.scan 102524278521 199183564800 45 3) (by decide +kernel)
    have h72 := @fauto_sound false 2000 (.power 2384285547 4526899200 43 2 3) (by decide +kernel)
    have h73 := @fauto_sound false 2000 (.power 2384285547 4526899200 47 1 3) (by decide +kernel)
    have h74 := @fauto_sound false 2000 (.scan 2384285547 4526899200 49 4) (by decide +kernel)
    have h75 := @fauto_sound false 2000 (.power 76912437 141465600 31 2 4) (by decide +kernel)
    have h76 := @fauto_sound false 2000 (.power 76912437 141465600 37 1 4) (by decide +kernel)
    have h77 := @fauto_sound false 2000 (.power 76912437 141465600 41 1 4) (by decide +kernel)
    have h78 := @fauto_sound false 2000 (.scan 3307234791 6224486400 45 4) (by decide +kernel)
    have h79 := @fauto_sound false 2000 (.power 76912437 141465600 43 2 4) (by decide +kernel)
    have h80 := @fauto_sound false 2000 (.scan 76912437 141465600 45 5) (by decide +kernel)
    have h81 := @fauto_sound false 2000 (.power 2230460673 4107217920 31 1 4) (by decide +kernel)
    have h82 := @fauto_sound false 2000 (.scan 2230460673 4107217920 33 5) (by decide +kernel)
    have h83 := @fauto_sound false 2000 (.power 2652153 4715520 29 3 5) (by decide +kernel)
    have h84 := @fauto_sound false 2000 (.power 82216743 150896640 37 1 4) (by decide +kernel)
    have h85 := @fauto_sound false 2000 (.power 82216743 150896640 41 1 4) (by decide +kernel)
    have h86 := @fauto_sound false 2000 (.scan 82216743 150896640 43 5) (by decide +kernel)
    have h87 := @fauto_sound false 2000 (.power 2652153 4715520 31 2 5) (by decide +kernel)
    have h88 := @fauto_sound false 2000 (.scan 2652153 4715520 33 6) (by decide +kernel)
    have h89 := @fauto_sound false 2000 (.power 115311 196480 23 2 6) (by decide +kernel)
    have h90 := @fauto_sound false 2000 (.scan 115311 196480 25 7) (by decide +kernel)
    have h91 := @fauto_sound false 2000 (.power 1461336303 2694919680 31 1 4) (by decide +kernel)
    have h92 := @fauto_sound false 2000 (.scan 1461336303 2694919680 33 5) (by decide +kernel)
    have h93 := @fauto_sound false 2000 (.power 50390907 89830656 29 2 5) (by decide +kernel)
    have h94 := @fauto_sound false 2000 (.scan 50390907 89830656 31 6) (by decide +kernel)
    have h95 := @fauto_sound false 2000 (.power 2190909 3742944 23 2 6) (by decide +kernel)
    have h96 := @fauto_sound false 2000 (.scan 2190909 3742944 25 7) (by decide +kernel)
    have h97 := @fauto_sound false 2000 (.power 6069 9824 19 3 7) (by decide +kernel)
    have h98 := @fauto_sound false 2000 (.scan 6069 9824 21 8) (by decide +kernel)
    have h99 := @fauto_sound false 2000 (.power 21 32 17 3 8) (by decide +kernel)
    have h100 := @fauto_sound false 2000 (.scan 21 32 19 9) (by decide +kernel)
    exact (split_prime (by decide) (by decide) h100 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h68 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h66 (fun _ => (split_power h64 h65))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h67))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h36 (fun _ => (split_power h34 h35))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h32 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h30 (fun _ => h29)) (by intro h; exact absurd h (by decide))) (fun _ => h28)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h31))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h18 (fun _ => (split_power h16 h17))) (fun _ => h15)) (by intro h; exact absurd h (by decide))) (fun _ => h14)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h8 (fun _ => (split_power h6 h7))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h4 (fun _ => h3)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => h2)) (by intro h; exact absurd h (by decide))) h5))) (fun _ => h1)) (by intro h; exact absurd h (by decide))) (fun _ => h0)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h12 (fun _ => h11)) (fun _ => h10)) (by intro h; exact absurd h (by decide))) (fun _ => h9)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h13)))) (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h26 (fun _ => h25)) (by intro h; exact absurd h (by decide))) (fun _ => h24)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h22 (fun _ => h21)) (fun _ => h20)) (by intro h; exact absurd h (by decide))) (fun _ => h19)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h23))) h27)))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h33))) (by intro h; exact absurd h (by decide))) (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h56 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h54 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h52 (fun _ => h51)) (by intro h; exact absurd h (by decide))) (fun _ => h50)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h53))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h46 (fun _ => h45)) (fun _ => h44)) (by intro h; exact absurd h (by decide))) (fun _ => h43)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h41 (fun _ => h40)) (by intro h; exact absurd h (by decide))) (fun _ => h39)) (fun _ => h38)) (by intro h; exact absurd h (by decide))) (fun _ => h37)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h42))) (split_power (split_prime (by decide) (by decide) h48 (fun _ => h47)) h49)))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h55))) (by intro h; exact absurd h (by decide))) (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h62 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h60 (fun _ => (split_power (split_prime (by decide) (by decide) h58 (fun _ => h57)) h59))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h61))) (by intro h; exact absurd h (by decide))) h63))))) (split_power (split_prime (by decide) (by decide) h98 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h90 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h88 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h86 (fun _ => h85)) (by intro h; exact absurd h (by decide))) (fun _ => h84)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h87))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h80 (fun _ => (split_power h78 h79))) (fun _ => h77)) (by intro h; exact absurd h (by decide))) (fun _ => h76)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h74 (fun _ => h73)) (by intro h; exact absurd h (by decide))) (fun _ => (split_power h71 h72))) (fun _ => h70)) (by intro h; exact absurd h (by decide))) (fun _ => h69)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h75))) (split_power (split_prime (by decide) (by decide) h82 (fun _ => h81)) h83)))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h89))) (by intro h; exact absurd h (by decide))) (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h96 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h94 (fun _ => (split_power (split_prime (by decide) (by decide) h92 (fun _ => h91)) h93))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h95))) (by intro h; exact absurd h (by decide))) h97)))) h99))))
  ·
    have h0 := @fauto_sound false 2000 (.power 2499 4104 19 1 7) (by decide +kernel)
    have h1 := @fauto_sound false 2000 (.power 1911857451 3593134080 41 1 3) (by decide +kernel)
    have h2 := @fauto_sound false 2000 (.scan 1911857451 3593134080 43 4) (by decide +kernel)
    have h3 := @fauto_sound false 2000 (.power 51671823 94556160 37 2 4) (by decide +kernel)
    have h4 := @fauto_sound false 2000 (.scan 51671823 94556160 39 5) (by decide +kernel)
    have h5 := @fauto_sound false 2000 (.power 1666833 2954880 31 2 5) (by decide +kernel)
    have h6 := @fauto_sound false 2000 (.scan 1666833 2954880 33 6) (by decide +kernel)
    have h7 := @fauto_sound false 2000 (.power 57477 98496 29 2 6) (by decide +kernel)
    have h8 := @fauto_sound false 2000 (.scan 57477 98496 31 7) (by decide +kernel)
    have h9 := @fauto_sound false 2000 (.power 2499 4104 23 2 7) (by decide +kernel)
    have h10 := @fauto_sound false 2000 (.scan 2499 4104 25 8) (by decide +kernel)
    have h11 := @fauto_sound false 2000 (.power 42483 69996 19 1 7) (by decide +kernel)
    have h12 := @fauto_sound false 2000 (.power 977109 1679904 29 1 6) (by decide +kernel)
    have h13 := @fauto_sound false 2000 (.scan 977109 1679904 31 7) (by decide +kernel)
    have h14 := @fauto_sound false 2000 (.power 42483 69996 23 2 7) (by decide +kernel)
    have h15 := @fauto_sound false 2000 (.scan 42483 69996 25 8) (by decide +kernel)
    have h16 := @fauto_sound false 2000 (.power 147 228 17 3 8) (by decide +kernel)
    have h17 := @fauto_sound false 2000 (.scan 147 228 19 9) (by decide +kernel)
    exact (split_prime (by decide) (by decide) h17 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h10 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h8 (fun _ => (split_power (split_prime (by decide) (by decide) h6 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h4 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h2 (fun _ => h1)) (by intro h; exact absurd h (by decide))) h3))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h5))) h7))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h9))) (by intro h; exact absurd h (by decide))) (fun _ => h0)) (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h15 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h13 (fun _ => h12)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h14))) (by intro h; exact absurd h (by decide))) (fun _ => h11)) h16))))
  ·
    have h0 := @fauto_sound false 2000 (.power 6872352459 13271040000 37 1 3) (by decide +kernel)
    have h1 := @fauto_sound false 2000 (.power 6872352459 13271040000 41 1 3) (by decide +kernel)
    have h2 := @fauto_sound false 2000 (.power 6872352459 13271040000 43 1 3) (by decide +kernel)
    have h3 := @fauto_sound false 2000 (.power 6872352459 13271040000 47 1 3) (by decide +kernel)
    have h4 := @fauto_sound false 2000 (.power 6872352459 13271040000 53 1 3) (by decide +kernel)
    have h5 := @fauto_sound false 2000 (.power 6872352459 13271040000 59 1 3) (by decide +kernel)
    have h6 := @fauto_sound false 2000 (.power 6872352459 13271040000 61 1 3) (by decide +kernel)
    have h7 := @fauto_sound false 2000 (.power 6872352459 13271040000 67 1 3) (by decide +kernel)
    have h8 := @fauto_sound false 2000 (.power 6872352459 13271040000 71 1 3) (by decide +kernel)
    have h9 := @fauto_sound false 2000 (.power 6872352459 13271040000 73 1 3) (by decide +kernel)
    have h10 := @fauto_sound false 2000 (.scan 6872352459 13271040000 75 4) (by decide +kernel)
    have h11 := @fauto_sound false 2000 (.power 221688789 414720000 31 2 4) (by decide +kernel)
    have h12 := @fauto_sound false 2000 (.power 221688789 414720000 37 1 4) (by decide +kernel)
    have h13 := @fauto_sound false 2000 (.power 221688789 414720000 41 1 4) (by decide +kernel)
    have h14 := @fauto_sound false 2000 (.power 9532617927 18247680000 47 1 3) (by decide +kernel)
    have h15 := @fauto_sound false 2000 (.power 9532617927 18247680000 53 1 3) (by decide +kernel)
    have h16 := @fauto_sound false 2000 (.power 9532617927 18247680000 59 1 3) (by decide +kernel)
    have h17 := @fauto_sound false 2000 (.scan 9532617927 18247680000 61 4) (by decide +kernel)
    have h18 := @fauto_sound false 2000 (.power 221688789 414720000 43 2 4) (by decide +kernel)
    have h19 := @fauto_sound false 2000 (.power 10419373083 19906560000 53 1 3) (by decide +kernel)
    have h20 := @fauto_sound false 2000 (.scan 10419373083 19906560000 55 4) (by decide +kernel)
    have h21 := @fauto_sound false 2000 (.power 221688789 414720000 47 2 4) (by decide +kernel)
    have h22 := @fauto_sound false 2000 (.scan 221688789 414720000 49 5) (by decide +kernel)
    have h23 := @fauto_sound false 2000 (.power 7644441 13824000 29 2 5) (by decide +kernel)
    have h24 := @fauto_sound false 2000 (.power 236977671 442368000 37 1 4) (by decide +kernel)
    have h25 := @fauto_sound false 2000 (.power 236977671 442368000 41 1 4) (by decide +kernel)
    have h26 := @fauto_sound false 2000 (.power 10190039853 19464192000 47 1 3) (by decide +kernel)
    have h27 := @fauto_sound false 2000 (.power 10190039853 19464192000 53 1 3) (by decide +kernel)
    have h28 := @fauto_sound false 2000 (.scan 10190039853 19464192000 55 4) (by decide +kernel)
    have h29 := @fauto_sound false 2000 (.power 236977671 442368000 43 2 4) (by decide +kernel)
    have h30 := @fauto_sound false 2000 (.power 236977671 442368000 47 1 4) (by decide +kernel)
    have h31 := @fauto_sound false 2000 (.scan 236977671 442368000 49 5) (by decide +kernel)
    have h32 := @fauto_sound false 2000 (.power 7644441 13824000 31 2 5) (by decide +kernel)
    have h33 := @fauto_sound false 2000 (.scan 7644441 13824000 33 6) (by decide +kernel)
    have h34 := @fauto_sound false 2000 (.power 332367 576000 23 2 6) (by decide +kernel)
    have h35 := @fauto_sound false 2000 (.power 9638643 17280000 31 1 5) (by decide +kernel)
    have h36 := @fauto_sound false 2000 (.scan 9638643 17280000 33 6) (by decide +kernel)
    have h37 := @fauto_sound false 2000 (.power 332367 576000 29 2 6) (by decide +kernel)
    have h38 := @fauto_sound false 2000 (.scan 332367 576000 31 7) (by decide +kernel)
    have h39 := @fauto_sound false 2000 (.power 17493 28800 19 2 7) (by decide +kernel)
    have h40 := @fauto_sound false 2000 (.power 11667831 20736000 31 1 5) (by decide +kernel)
    have h41 := @fauto_sound false 2000 (.scan 11667831 20736000 33 6) (by decide +kernel)
    have h42 := @fauto_sound false 2000 (.power 402339 691200 29 2 6) (by decide +kernel)
    have h43 := @fauto_sound false 2000 (.scan 402339 691200 31 7) (by decide +kernel)
    have h44 := @fauto_sound false 2000 (.power 17493 28800 23 2 7) (by decide +kernel)
    have h45 := @fauto_sound false 2000 (.scan 17493 28800 25 8) (by decide +kernel)
    have h46 := @fauto_sound false 2000 (.power 5650239 9824000 23 1 6) (by decide +kernel)
    have h47 := @fauto_sound false 2000 (.scan 5650239 9824000 25 7) (by decide +kernel)
    have h48 := @fauto_sound false 2000 (.power 297381 491200 19 2 7) (by decide +kernel)
    have h49 := @fauto_sound false 2000 (.scan 297381 491200 21 8) (by decide +kernel)
    have h50 := @fauto_sound false 2000 (.power 1029 1600 17 3 8) (by decide +kernel)
    have h51 := @fauto_sound false 2000 (.scan 1029 1600 19 9) (by decide +kernel)
    exact (split_prime (by decide) (by decide) h51 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h45 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h43 (fun _ => (split_power (split_prime (by decide) (by decide) h41 (fun _ => h40)) h42))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h44))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h38 (fun _ => (split_power (split_prime (by decide) (by decide) h36 (fun _ => h35)) h37))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h33 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h31 (fun _ => h30)) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h28 (fun _ => h27)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => h26)) (by intro h; exact absurd h (by decide))) h29))) (fun _ => h25)) (by intro h; exact absurd h (by decide))) (fun _ => h24)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h32))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h22 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h20 (fun _ => h19)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h21))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h17 (fun _ => h16)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => h15)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => h14)) (by intro h; exact absurd h (by decide))) h18))) (fun _ => h13)) (by intro h; exact absurd h (by decide))) (fun _ => h12)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h10 (fun _ => h9)) (fun _ => h8)) (by intro h; exact absurd h (by decide))) (fun _ => h7)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => h6)) (fun _ => h5)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => h4)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => h3)) (by intro h; exact absurd h (by decide))) (fun _ => h2)) (fun _ => h1)) (by intro h; exact absurd h (by decide))) (fun _ => h0)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h11))) h23))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h34))) (by intro h; exact absurd h (by decide))) h39))) (split_power (split_prime (by decide) (by decide) h49 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h47 (fun _ => h46)) (by intro h; exact absurd h (by decide))) h48))) h50))))
  ·
    have h0 := @fauto_sound false 2000 (.power 1551821523 2904076800 31 1 4) (by decide +kernel)
    have h1 := @fauto_sound false 2000 (.power 1551821523 2904076800 37 1 4) (by decide +kernel)
    have h2 := @fauto_sound false 2000 (.power 1551821523 2904076800 41 1 4) (by decide +kernel)
    have h3 := @fauto_sound false 2000 (.power 1551821523 2904076800 43 1 4) (by decide +kernel)
    have h4 := @fauto_sound false 2000 (.scan 1551821523 2904076800 45 5) (by decide +kernel)
    have h5 := @fauto_sound false 2000 (.power 53511087 96802560 29 2 5) (by decide +kernel)
    have h6 := @fauto_sound false 2000 (.power 53511087 96802560 31 1 5) (by decide +kernel)
    have h7 := @fauto_sound false 2000 (.scan 53511087 96802560 33 6) (by decide +kernel)
    have h8 := @fauto_sound false 2000 (.power 2326569 4033440 23 2 6) (by decide +kernel)
    have h9 := @fauto_sound false 2000 (.scan 2326569 4033440 25 7) (by decide +kernel)
    have h10 := @fauto_sound false 2000 (.power 122451 201672 19 2 7) (by decide +kernel)
    have h11 := @fauto_sound false 2000 (.scan 122451 201672 21 8) (by decide +kernel)
    have h12 := @fauto_sound false 2000 (.power 7203 11204 17 2 8) (by decide +kernel)
    have h13 := @fauto_sound false 2000 (.scan 7203 11204 19 9) (by decide +kernel)
    exact (split_prime (by decide) (by decide) h13 (fun _ => (split_power (split_prime (by decide) (by decide) h11 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h9 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h7 (fun _ => h6)) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h4 (fun _ => h3)) (fun _ => h2)) (by intro h; exact absurd h (by decide))) (fun _ => h1)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => h0)) h5))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h8))) (by intro h; exact absurd h (by decide))) h10))) h12)))
  ·
    have h0 := @fauto_sound false 2000 (.scan 50421 78432 17 9) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound false 2000 (.scan 352947 549028 17 9) (by decide +kernel)
    exact h0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked10 : Checked 10 := by
  intro u hu
  by_cases large : 5 ≤ u
  · exact tooMany large (by decide +kernel)
  interval_cases u
  ·
    have h0 := @fauto_sound false 2000 (.power 140252091 265420800 37 1 4) (by decide +kernel)
    have h1 := @fauto_sound false 2000 (.power 140252091 265420800 41 1 4) (by decide +kernel)
    have h2 := @fauto_sound false 2000 (.power 6030839913 11678515200 47 1 3) (by decide +kernel)
    have h3 := @fauto_sound false 2000 (.power 6030839913 11678515200 53 1 3) (by decide +kernel)
    have h4 := @fauto_sound false 2000 (.power 6030839913 11678515200 59 1 3) (by decide +kernel)
    have h5 := @fauto_sound false 2000 (.power 6030839913 11678515200 61 1 3) (by decide +kernel)
    have h6 := @fauto_sound false 2000 (.power 6030839913 11678515200 67 1 3) (by decide +kernel)
    have h7 := @fauto_sound false 2000 (.power 6030839913 11678515200 71 1 3) (by decide +kernel)
    have h8 := @fauto_sound false 2000 (.power 6030839913 11678515200 73 1 3) (by decide +kernel)
    have h9 := @fauto_sound false 2000 (.power 6030839913 11678515200 79 1 3) (by decide +kernel)
    have h10 := @fauto_sound false 2000 (.scan 6030839913 11678515200 81 4) (by decide +kernel)
    have h11 := @fauto_sound false 2000 (.power 140252091 265420800 43 2 4) (by decide +kernel)
    have h12 := @fauto_sound false 2000 (.power 6591848277 12740198400 53 1 3) (by decide +kernel)
    have h13 := @fauto_sound false 2000 (.power 6591848277 12740198400 59 1 3) (by decide +kernel)
    have h14 := @fauto_sound false 2000 (.power 6591848277 12740198400 61 1 3) (by decide +kernel)
    have h15 := @fauto_sound false 2000 (.power 6591848277 12740198400 67 1 3) (by decide +kernel)
    have h16 := @fauto_sound false 2000 (.power 6591848277 12740198400 71 1 3) (by decide +kernel)
    have h17 := @fauto_sound false 2000 (.power 6591848277 12740198400 73 1 3) (by decide +kernel)
    have h18 := @fauto_sound false 2000 (.scan 6591848277 12740198400 75 4) (by decide +kernel)
    have h19 := @fauto_sound false 2000 (.power 140252091 265420800 47 2 4) (by decide +kernel)
    have h20 := @fauto_sound false 2000 (.power 7433360823 14332723200 59 1 3) (by decide +kernel)
    have h21 := @fauto_sound false 2000 (.power 7433360823 14332723200 61 1 3) (by decide +kernel)
    have h22 := @fauto_sound false 2000 (.power 7433360823 14332723200 67 1 3) (by decide +kernel)
    have h23 := @fauto_sound false 2000 (.power 7433360823 14332723200 71 1 3) (by decide +kernel)
    have h24 := @fauto_sound false 2000 (.scan 7433360823 14332723200 73 4) (by decide +kernel)
    have h25 := @fauto_sound false 2000 (.power 140252091 265420800 53 2 4) (by decide +kernel)
    have h26 := @fauto_sound false 2000 (.power 8274873369 15925248000 61 1 3) (by decide +kernel)
    have h27 := @fauto_sound false 2000 (.power 8274873369 15925248000 67 1 3) (by decide +kernel)
    have h28 := @fauto_sound false 2000 (.power 8274873369 15925248000 71 1 3) (by decide +kernel)
    have h29 := @fauto_sound false 2000 (.scan 8274873369 15925248000 73 4) (by decide +kernel)
    have h30 := @fauto_sound false 2000 (.power 140252091 265420800 59 2 4) (by decide +kernel)
    have h31 := @fauto_sound false 2000 (.scan 140252091 265420800 61 5) (by decide +kernel)
    have h32 := @fauto_sound false 2000 (.power 4524261 8294400 31 2 5) (by decide +kernel)
    have h33 := @fauto_sound false 2000 (.power 4524261 8294400 37 1 5) (by decide +kernel)
    have h34 := @fauto_sound false 2000 (.power 4524261 8294400 41 1 5) (by decide +kernel)
    have h35 := @fauto_sound false 2000 (.power 9143531481 17517772800 53 1 3) (by decide +kernel)
    have h36 := @fauto_sound false 2000 (.power 9143531481 17517772800 59 1 3) (by decide +kernel)
    have h37 := @fauto_sound false 2000 (.scan 9143531481 17517772800 61 4) (by decide +kernel)
    have h38 := @fauto_sound false 2000 (.power 194543223 364953600 47 2 4) (by decide +kernel)
    have h39 := @fauto_sound false 2000 (.power 194543223 364953600 53 1 4) (by decide +kernel)
    have h40 := @fauto_sound false 2000 (.scan 194543223 364953600 55 5) (by decide +kernel)
    have h41 := @fauto_sound false 2000 (.power 4524261 8294400 43 2 5) (by decide +kernel)
    have h42 := @fauto_sound false 2000 (.power 212640267 398131200 53 1 4) (by decide +kernel)
    have h43 := @fauto_sound false 2000 (.scan 212640267 398131200 55 5) (by decide +kernel)
    have h44 := @fauto_sound false 2000 (.power 4524261 8294400 47 2 5) (by decide +kernel)
    have h45 := @fauto_sound false 2000 (.scan 4524261 8294400 49 6) (by decide +kernel)
    have h46 := @fauto_sound false 2000 (.power 156009 276480 29 2 6) (by decide +kernel)
    have h47 := @fauto_sound false 2000 (.power 4836279 8847360 37 1 5) (by decide +kernel)
    have h48 := @fauto_sound false 2000 (.power 4836279 8847360 41 1 5) (by decide +kernel)
    have h49 := @fauto_sound false 2000 (.power 9774119859 18685624320 53 1 3) (by decide +kernel)
    have h50 := @fauto_sound false 2000 (.scan 9774119859 18685624320 55 4) (by decide +kernel)
    have h51 := @fauto_sound false 2000 (.power 207959997 389283840 47 2 4) (by decide +kernel)
    have h52 := @fauto_sound false 2000 (.scan 207959997 389283840 49 5) (by decide +kernel)
    have h53 := @fauto_sound false 2000 (.power 4836279 8847360 43 2 5) (by decide +kernel)
    have h54 := @fauto_sound false 2000 (.scan 4836279 8847360 45 6) (by decide +kernel)
    have h55 := @fauto_sound false 2000 (.power 156009 276480 31 2 6) (by decide +kernel)
    have h56 := @fauto_sound false 2000 (.scan 156009 276480 33 7) (by decide +kernel)
    have h57 := @fauto_sound false 2000 (.power 6783 11520 23 2 7) (by decide +kernel)
    have h58 := @fauto_sound false 2000 (.scan 6783 11520 25 8) (by decide +kernel)
    have h59 := @fauto_sound false 2000 (.power 357 576 19 2 8) (by decide +kernel)
    have h60 := @fauto_sound false 2000 (.scan 238119 414720 31 7) (by decide +kernel)
    have h61 := @fauto_sound false 2000 (.power 8211 13824 29 2 7) (by decide +kernel)
    have h62 := @fauto_sound false 2000 (.scan 8211 13824 31 8) (by decide +kernel)
    have h63 := @fauto_sound false 2000 (.power 357 576 23 2 8) (by decide +kernel)
    have h64 := @fauto_sound false 2000 (.scan 357 576 25 9) (by decide +kernel)
    have h65 := @fauto_sound false 2000 (.power 115311 196480 23 1 7) (by decide +kernel)
    have h66 := @fauto_sound false 2000 (.scan 115311 196480 25 8) (by decide +kernel)
    have h67 := @fauto_sound false 2000 (.power 6069 9824 19 2 8) (by decide +kernel)
    have h68 := @fauto_sound false 2000 (.scan 6069 9824 21 9) (by decide +kernel)
    have h69 := @fauto_sound false 2000 (.power 21 32 17 3 9) (by decide +kernel)
    have h70 := @fauto_sound false 2000 (.scan 21 32 19 10) (by decide +kernel)
    exact (split_prime (by decide) (by decide) h70 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h64 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h62 (fun _ => (split_power h60 h61))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h63))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h58 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h56 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h54 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h52 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h50 (fun _ => h49)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h51))) (by intro h; exact absurd h (by decide))) h53))) (fun _ => h48)) (by intro h; exact absurd h (by decide))) (fun _ => h47)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h55))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h45 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h43 (fun _ => h42)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h44))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h40 (fun _ => h39)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h37 (fun _ => h36)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => h35)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h38))) (by intro h; exact absurd h (by decide))) h41))) (fun _ => h34)) (by intro h; exact absurd h (by decide))) (fun _ => h33)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h31 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h29 (fun _ => h28)) (by intro h; exact absurd h (by decide))) (fun _ => h27)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => h26)) h30))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h24 (fun _ => h23)) (by intro h; exact absurd h (by decide))) (fun _ => h22)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => h21)) (fun _ => h20)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h25))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h18 (fun _ => h17)) (fun _ => h16)) (by intro h; exact absurd h (by decide))) (fun _ => h15)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => h14)) (fun _ => h13)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => h12)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h19))) (by intro h; exact absurd h (by decide))) (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h10 (fun _ => h9)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => h8)) (fun _ => h7)) (by intro h; exact absurd h (by decide))) (fun _ => h6)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => h5)) (fun _ => h4)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => h3)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) (fun _ => h2)) (by intro h; exact absurd h (by decide))) h11))) (fun _ => h1)) (by intro h; exact absurd h (by decide))) (fun _ => h0)) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h32))) h46))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h57))) (by intro h; exact absurd h (by decide))) h59))) (split_power (split_prime (by decide) (by decide) h68 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h66 (fun _ => h65)) (by intro h; exact absurd h (by decide))) h67))) h69))))
  ·
    have h0 := @fauto_sound false 2000 (.power 2499 4104 19 1 8) (by decide +kernel)
    have h1 := @fauto_sound false 2000 (.power 1666833 2954880 31 1 6) (by decide +kernel)
    have h2 := @fauto_sound false 2000 (.scan 1666833 2954880 33 7) (by decide +kernel)
    have h3 := @fauto_sound false 2000 (.power 57477 98496 29 2 7) (by decide +kernel)
    have h4 := @fauto_sound false 2000 (.scan 57477 98496 31 8) (by decide +kernel)
    have h5 := @fauto_sound false 2000 (.power 2499 4104 23 2 8) (by decide +kernel)
    have h6 := @fauto_sound false 2000 (.scan 2499 4104 25 9) (by decide +kernel)
    have h7 := @fauto_sound false 2000 (.power 147 228 17 2 9) (by decide +kernel)
    have h8 := @fauto_sound false 2000 (.scan 147 228 19 10) (by decide +kernel)
    exact (split_prime (by decide) (by decide) h8 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h6 (fun _ => (split_power (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) (split_prime (by decide) (by decide) h4 (fun _ => (split_power (split_prime (by decide) (by decide) h2 (fun _ => h1)) h3))) (by intro h; exact absurd h (by decide))) (by intro h; exact absurd h (by decide))) h5))) (by intro h; exact absurd h (by decide))) (fun _ => h0)) h7)))
  ·
    have h0 := @fauto_sound false 2000 (.scan 1029 1600 17 10) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound false 2000 (.scan 7203 11204 17 10) (by decide +kernel)
    exact h0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked11 : Checked 11 := by
  intro u hu
  by_cases large : 3 ≤ u
  · exact tooMany large (by decide +kernel)
  interval_cases u
  ·
    have h0 := @fauto_sound false 2000 (.scan 21 32 17 11) (by decide +kernel)
    exact h0
  ·
    have h0 := @fauto_sound false 2000 (.scan 147 228 17 11) (by decide +kernel)
    exact h0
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
    (h3 : b.factorization 3 = 1) (h5 : ¬ 5 ∣ b) (h7 : 7 ∣ b) (h11 : ¬ 11 ∣ b) (h13 : ¬ 13 ∣ b)
    (hc : 5 ≤ (b*q).primeFactors.card) (largest : ∀ p ∈ b.primeFactors, p < q) :
    ∃ ys : Coordinates, primeCoordinates b = (3,1)::(7,b.factorization 7)::ys ∧ 2 ≤ ys.length ∧ TailFits 17 (ys ++ [(q,1)]) := by
  have ob := ho.of_dvd_nat (dvd_mul_right b q)
  have h3d := (Nat.prime_three.dvd_iff_one_le_factorization ob.pos.ne').mpr (by omega)
  have pf := fangSupportPrefix_of_divisibility (next := 17) (ps := [3,7]) ob
    (by decide) (by decide) (by
      intro p hp lt
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | omega | simp [h3d,h5,h7,h11,h13])
  let tail := b.primeFactors.filter (17 ≤ ·)
  have sm (p : ℕ) : p ∈ [3,7] ↔ p ∈ b.primeFactors ∧ p < 17 := by
    rw [← List.mem_toFinset, ← pf, Finset.mem_filter]
  have lg (p : ℕ) : p ∈ tail.sort ↔ p ∈ b.primeFactors ∧ 17 ≤ p := by
    simp only [tail,mem_sort,mem_filter]
  have sorted : b.primeFactors.sort = [3,7] ++ tail.sort := by
    apply b.primeFactors.sortedLT_sort.pairwise.eq_of_mem_iff
    · refine List.pairwise_append.mpr ⟨by decide,tail.sortedLT_sort.pairwise,?_⟩
      intro p hp r hr
      exact ((sm p).mp hp).2.trans_le ((lg r).mp hr).2
    · intro p
      rw [mem_sort,List.mem_append,sm,lg]
      exact ⟨fun h => (lt_or_ge p 17).imp (And.intro h) (And.intro h),fun h => h.elim And.left And.left⟩
  let ys : Coordinates := tail.sort.map (fun p => (p,b.factorization p))
  have coords : primeCoordinates b = [(3,1),(7,b.factorization 7)] ++ ys := by
    simp only [primeCoordinates,sorted,List.map_append,List.map_cons,List.map_nil,h3,ys]
  have card : (b*q).primeFactors.card = b.primeFactors.card+1 := by
    rw [Nat.primeFactors_mul ob.pos.ne' hq.ne_zero,hq.primeFactors,union_singleton]
    exact card_insert_of_notMem fun mem => (lt_irrefl q) (largest q mem)
  have len := primeCoordinates_length b
  rw [coords,List.length_append] at len
  have got : 2 ≤ ys.length := by simp only [List.length_cons,List.length_nil] at len; omega
  have hq17 : 17 ≤ q := by
    have h := List.length_pos_iff.mp (show 0 < ys.length by omega)
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    exact ((lg p).mp hp).2.trans (largest _ ((lg p).mp hp).1).le
  have oq := ho.of_dvd_nat (dvd_mul_left q b)
  have inB (x : ℕ×ℕ) (hx : x ∈ ys) : x ∈ primeCoordinates b := by
    rw [coords]; exact List.mem_append_right _ hx
  have fits : TailFits 17 (ys ++ [(q,1)]) := by
    apply tailFits_of_sorted (by decide)
    · intro x hx
      rcases List.mem_append.mp hx with left|right
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp left
        exact ((lg p).mp hp).2
      · rw [List.mem_singleton.mp right]
        change 17 ≤ q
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
  exact ⟨ys,coords,got,fits⟩

-- Keep an independent lower bound on the product and upper bound on the index.
private def Possible (m s d : ℕ) (xs : Coordinates) :=
  m*number xs < 10^21 ∧ 2*d*number xs < s*divisorSum xs

private theorem peel {m s d p e l : ℕ} {xs : Coordinates}
    (h : Possible m s d ((p,e)::xs)) (lo : 1 < l) (le : l ≤ p) (he : 0 < e) :
    Possible (m*l) (s*l) (d*(l-1)) xs := by
  have pos := lo.trans_le le
  have r := (index_le_limitingIndex (e:=e) pos).trans (limitingIndex_antitone lo le)
  unfold index limitingIndex at r
  rw [div_le_div_iff₀ (by positivity) (sub_pos.mpr (by exact_mod_cast lo))] at r
  have a : powerSum p e * (l-1) ≤ l * p^e := by
    exact_mod_cast (show (powerSum p e : ℚ) * ((l-1 : ℕ):ℚ) ≤ l * (p:ℚ)^e by
      rwa [Nat.cast_sub lo.le,Nat.cast_one])
  obtain ⟨size,ab⟩ := h
  rw [number_cons,← Nat.mul_assoc] at size
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m
    (le.trans (Nat.le_self_pow he.ne' p)))) size,?_⟩
  change 2*d*(p^e*number xs) < s*(powerSum p e * divisorSum xs) at ab
  apply Nat.lt_of_mul_lt_mul_right (a := p^e)
  calc
    2*(d*(l-1))*number xs*p^e = 2*d*(p^e*number xs)*(l-1) := by ac_rfl
    _ < s*(powerSum p e*divisorSum xs)*(l-1) := Nat.mul_lt_mul_of_pos_right ab (by omega)
    _ = s*(powerSum p e*(l-1))*divisorSum xs := by ac_rfl
    _ ≤ s*(l*p^e)*divisorSum xs := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left s a)
    _ = s*l*divisorSum xs*p^e := by ac_rfl

private def feasible (m s d p k : ℕ) :=
  decide (m*minimum p k < 10^21 ∧ 2*d*denominator p k < s*numerator p k)

private theorem feasible_of {m s d p : ℕ} {xs : Coordinates} (h : Possible m s d xs)
    (lo : 1 < p) (fit : TailFits p xs) : feasible m s d p xs.length = true := by
  apply decide_eq_true
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left m (minimum_le fit)) h.1,?_⟩
  have r := prod_le_ceiling lo fit
  rw [coordinate_index_eq,ceiling_eq lo,div_le_div_iff₀
    (by exact_mod_cast number_pos (tail_primes fit)) (by exact_mod_cast denominator_pos lo _)] at r
  have a : divisorSum xs * denominator p xs.length ≤ numerator p xs.length * number xs := by
    exact_mod_cast r
  apply Nat.lt_of_mul_lt_mul_right (a := number xs)
  calc
    2*d*denominator p xs.length*number xs = 2*d*number xs*denominator p xs.length := by ac_rfl
    _ < s*divisorSum xs*denominator p xs.length := Nat.mul_lt_mul_of_pos_right h.2 (denominator_pos lo _)
    _ ≤ s*numerator p xs.length*number xs := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left s a

private theorem min_mono (p : ℕ) (hp : 1 ≤ p) {k r : ℕ} (le : k ≤ r) : minimum p k ≤ minimum p r := by
  induction r generalizing p k with
  | zero => rw [Nat.eq_zero_of_le_zero le]
  | succ r ih =>
    have pl := hp.trans (advance_ge p 32)
    cases k with
    | zero =>
      change 1 ≤ advance 32 p * minimum (advance 32 p+1) r
      exact le_trans (by decide : 1 ≤ 1*1) (Nat.mul_le_mul pl (show 1 ≤ minimum (advance 32 p+1) r from
        ih _ (by omega) (Nat.zero_le r)))
    | succ k =>
      simp only [minimum]
      exact Nat.mul_le_mul_left _ (ih _ (by omega) (by omega))

private def viable (a b c d k : ℕ) :=
  feasible (21*a*b*c*d) (28*a*b*c*d) (18*(a-1)*(b-1)*(c-1)*(d-1)) (d+2) k

set_option maxHeartbeats 2000000 in
private theorem shape {a b c d i j k l : ℕ} {ts : Coordinates}
    (h : Possible 21 28 18 ((a,i)::(b,j)::(c,k)::(d,l)::ts))
    (fit : TailFits 17 ((a,i)::(b,j)::(c,k)::(d,l)::ts)) (len : ts.length ≤ 9) :
    d ≤ 71 ∧ viable a b c d ts.length = true := by
  obtain ⟨ha,pa,_,_,hi,hb,pb,prb,_,hj,hc,pc,prc,_,hk,hd,pd,prd,fitOdd,hl,rest⟩ := fit
  have h3 := peel (peel (peel h (by omega : 1 < a) le_rfl hi)
    prb.one_lt le_rfl hj) prc.one_lt le_rfl hk
  have h4 := peel h3 prd.one_lt le_rfl hl
  refine ⟨?_,feasible_of h4 (by omega) rest⟩
  have b' : 19 ≤ b := by omega
  have c' := advance_le (by omega : 21 ≤ c) prc 32
  rw [show advance 32 21 = 23 by decide +kernel] at c'
  have h' := peel (peel (peel h (by decide : 1 < 17) ha hi) (by decide : 1 < 19) b' hj)
    (by decide : 1 < 23) c' hk
  by_contra! big
  have f := feasible_of h' (by decide : 1 < 72) ⟨big,pd,prd,fitOdd,hl,rest⟩
  have none : ∀ t ∈ List.range 11, feasible (21*17*19*23) (28*17*19*23) (18*16*18*22) 72 t = false := by decide +kernel
  rw [none _ (List.mem_range.mpr (by simp; omega))] at f
  contradiction

private def pre (a b c d w i j k l : ℕ) : Coordinates := [(3,1),(7,w),(a,i),(b,j),(c,k),(d,l)]

private def dataFor (a b c d : ℕ) : CentralCoverData :=
  let base := pre a b c d 1 1 1 1 1
  let ds := (sortedDivisors base).takeWhile (· < number base)
  let seed := smallPrefix 1024 ds
  let high := seed.sum - 106
  let more := CentralCoverData.growUntil 106 ((divisorSum base - number base) / 2) high (ds.drop seed.length)
  ⟨seed, more, 106, high⟩

private def seedOk (a b c d : ℕ) : Bool :=
  let base := pre a b c d 1 1 1 1 1
  let data := dataFor a b c d
  let total := divisorSum base - number base
  data.ok (number base) total && lowDensityOk data.seed 106 10 && decide (2*106 ≤ total) &&
    [7,a,b,c,d].all (fun q => decide (q ∣ number base ∧ q*10+2*106 ≤ ordCompl[q] (number base)))

private def primes : List ℕ := [17,19,23,29,31,37,41,43,47,53,59,61,67,71]

private def testSeed (a b c d : ℕ) : Bool :=
  if a < b ∧ b < c ∧ c < d ∧ (List.range 10).any (viable a b c d) = true then
    seedOk a b c d
  else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tables : primes.all (fun a => primes.all (fun b => primes.all (fun c =>
    primes.all (testSeed a b c)))) = true := by decide +kernel

set_option maxHeartbeats 2600000 in
private theorem prime_mem {p : ℕ} (hp : Nat.Prime p) (lo : 17 ≤ p) (hi : p ≤ 71) : p ∈ primes := by
  interval_cases p <;> first | exact absurd hp (by decide) | decide

private theorem getTable {a b c d r : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b) (hc : Nat.Prime c) (hd : Nat.Prime d)
    (lo : 17 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d) (hi : d ≤ 71) (len : r ≤ 9)
    (feas : viable a b c d r = true) : seedOk a b c d = true := by
  have h := tables
  simp only [List.all_eq_true] at h
  have ok := h a (prime_mem ha lo (by omega)) b (prime_mem hb (by omega) (by omega)) c (prime_mem hc (by omega) (by omega)) d (prime_mem hd (by omega) hi)
  have f : (List.range 10).any (viable a b c d) = true := List.any_eq_true.mpr ⟨r,List.mem_range.mpr (by omega),feas⟩
  simpa only [testSeed,if_pos (And.intro ab (And.intro bc (And.intro cd f)))] using ok

set_option maxHeartbeats 1600000 in
private theorem baseCover {a b c d w i j k l : ℕ}
    (valid : PrimeCoordinates (pre a b c d w i j k l)) (ok : seedOk a b c d = true)
    (hw0 : 0 < w) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) :
    let m := number (pre a b c d w i j k l)
    let seed := (dataFor a b c d).seed
    Covered m.properDivisors 106 ((∑ x ∈ m.properDivisors, x)-106) ∧
    DenseLowSums m.properDivisors 106 10 ∧ seed.Nodup ∧ seed.toFinset ⊆ m.properDivisors := by
  intro m seed
  let base := pre a b c d 1 1 1 1 1
  let u := number base
  have hbase : PrimeCoordinates base := by
    simpa [base,pre,PrimeCoordinates] using (show PrimeCoordinates (pre a b c d w i j k l) from valid)
  have hp := valid.1
  simp [pre] at hp
  simp only [seedOk,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨hdata,hdense⟩,hw⟩,hpr⟩ := ok
  have hsum := properSum_of_validCoordinates hbase
  have hu : 0 < u := number_pos hbase.1
  have cov := CentralCoverData.sound hsum hdata
  obtain ⟨nd,sub⟩ := CentralCoverData.seed_sound hdata
  have dense := (lowDensityOk_sound nd hdense).mono sub
  let v := 7^(w-1)*a^(i-1)*b^(j-1)*c^(k-1)*d^(l-1)
  have hv : 0 < v := by
    have aa : Nat.Prime a := valid.1 (a,i) (by simp [pre])
    have bb : Nat.Prime b := valid.1 (b,j) (by simp [pre])
    have cc : Nat.Prime c := valid.1 (c,k) (by simp [pre])
    have dd : Nat.Prime d := valid.1 (d,l) (by simp [pre])
    have := aa.pos; have := bb.pos; have := cc.pos; have := dd.pos; unfold v; positivity
  have eq : m = u*v := by
    have decomp (x y : ℕ) (h : 0 < y) : x^y = x*x^(y-1) := by rw [← pow_succ',Nat.sub_add_cancel h]
    simp only [m,pre,u,base,number,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      pow_one,decomp 7 w hw0,decomp a i hi,decomp b j hj,decomp c k hk,decomp d l hl,v]
    ring
  rw [eq]
  have sub' := properDivisors_subset_of_dvd (Nat.mul_pos hu hv) (dvd_mul_right u v)
  refine ⟨cover_mul_existing_prime_factors hu hv (by decide : 0 < 10) (hsum.symm ▸ hw)
    (hsum.symm ▸ cov) dense ?_,dense.mono sub',nd,fun _ hx => sub' (sub hx)⟩
  intro q hq hqv
  have mem : q ∈ [7,a,b,c,d] := by
    simp only [v,hq.dvd_mul] at hqv
    rcases hqv with (((h|h)|h)|h)|h
    · simp [(Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow h)]
    · have p : Nat.Prime a := valid.1 (a,i) (by simp [pre])
      simp [(Nat.prime_dvd_prime_iff_eq hq p).mp (hq.dvd_of_dvd_pow h)]
    · have p : Nat.Prime b := valid.1 (b,j) (by simp [pre])
      simp [(Nat.prime_dvd_prime_iff_eq hq p).mp (hq.dvd_of_dvd_pow h)]
    · have p : Nat.Prime c := valid.1 (c,k) (by simp [pre])
      simp [(Nat.prime_dvd_prime_iff_eq hq p).mp (hq.dvd_of_dvd_pow h)]
    · have p : Nat.Prime d := valid.1 (d,l) (by simp [pre])
      simp [(Nat.prime_dvd_prime_iff_eq hq p).mp (hq.dvd_of_dvd_pow h)]
  obtain ⟨dvd,ord⟩ := hpr q mem
  refine ⟨dvd,ord.trans ?_⟩
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  exact le_trans (Nat.le_add_left _ _) (Nat.le_succ _)

private theorem size_floor {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) : p^xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [number]
  | cons z xs ih =>
    obtain ⟨t,e⟩ := z
    obtain ⟨le,_,_,_,he,rest⟩ := fit
    rw [List.length_cons,pow_succ',number_cons]
    exact Nat.mul_le_mul (le.trans (Nat.le_self_pow he.ne' _)) (ih (weaken (by omega : p ≤ t+2) rest))

-- For long tails, each next prime is small compared with the preceding product.
-- In the shortest case use the explicit search bound instead.
set_option maxHeartbeats 1500000 in
private theorem liftTail {xs ys : Coordinates} {q start : ℕ}
    (lo : 4000000 ≤ number xs) (ratio : 4*number xs ≤ 3*divisorSum xs)
    (many : bounded ys ∨ (3 ≤ ys.length ∨ 80000000 ≤ number xs) ∧
      (2 ≤ ys.length ∨ 1600000000 ≤ number xs))
    (st : 20 ≤ start) (fit : TailFits start (ys ++ [(q,1)]))
    (size : number xs*number (ys ++ [(q,1)]) < 10^21) : knownTailLiftOk 106 10 xs ys = true := by
  induction ys generalizing xs start with
  | nil => rfl
  | cons z ys ih =>
    obtain ⟨p,e⟩ := z
    obtain ⟨le,pp,pr,odd,he,rest⟩ := fit
    have hp : 20 ≤ p := st.trans le
    have pow := hp.trans (Nat.le_self_pow he.ne' p)
    have limit (k t m : ℕ) (hk : k ≤ ys.length+2) (hm : m ≤ number xs)
        (ht : 10^21 ≤ m*t^k) : p < t := by
      by_contra! bad
      have h : TailFits p (((p,e)::ys) ++ [(q,1)]) := ⟨le_rfl,pp,pr,odd,he,rest⟩
      apply size.not_ge
      apply ht.trans
      refine Nat.mul_le_mul hm (le_trans ?_ (size_floor h))
      exact le_trans (Nat.pow_le_pow_left bad _) (Nat.pow_le_pow_right pr.pos (by simp; omega))
    have first : p*10+2*106 ≤ divisorSum xs - number xs + 1 := by
      rcases many with h|⟨m3,m2⟩
      · have h' : p ≤ 20000 := h.1
        omega
      · simp only [List.length_cons] at m3 m2
        rcases m3 with long|mid
        · have := limit 4 6000 4000000 (by omega) lo (by decide)
          omega
        rcases m2 with long|large
        · have := limit 3 40000 80000000 (by omega) mid (by decide)
          omega
        have := limit 2 2000000 1600000000 (by omega) large (by decide)
        omega
    simp only [knownTailLiftOk,Bool.and_eq_true,decide_eq_true_eq]
    have sz : number (xs ++ [(p,e)]) = number xs*p^e := by simp [number_append,number]
    have grow := Nat.mul_le_mul_left (number xs) pow
    refine ⟨⟨first,?_⟩,ih (xs := xs ++ [(p,e)]) ?_ ?_ ?_ (by omega) rest ?_⟩
    · have := Nat.mul_le_mul_right (divisorSum xs - number xs) (by omega : 4 ≤ p+1)
      omega
    · omega
    · have more := Nat.mul_le_mul ratio (powerSum_ge_pow p e)
      simp only [Nat.mul_assoc] at more
      rw [sz,divisorSum_append]
      change 4*(number xs*p^e) ≤ 3*(divisorSum xs*(powerSum p e*1))
      simpa only [Nat.mul_one] using more
    · rcases many with h|⟨m3,m2⟩
      · exact Or.inl h.2
      simp only [List.length_cons] at m3
      exact Or.inr ⟨Or.inr (by omega),by omega⟩
    · rw [sz,Nat.mul_assoc]
      exact size
set_option maxHeartbeats 3000000 in
private theorem centered {m q a b c d w i j k l : ℕ} {ys : Coordinates}
    (hw : 1 ≤ w) (hm : 0 < m) (coords : primeCoordinates m = pre a b c d w i j k l ++ ys)
    (fit : TailFits 17 ((a,i)::(b,j)::(c,k)::(d,l)::ys ++ [(q,1)]))
    (poss : Possible 21 28 18 ((a,i)::(b,j)::(c,k)::(d,l)::ys ++ [(q,1)]))
    (bound : m*q < 10^21) (lo : 1 ≤ ys.length) (hi : ys.length ≤ 8) (many : bounded ys ∨ 3 ≤ ys.length) :
    central m.properDivisors 106 ∧ 1000000 ≤ ∑ x ∈ m.properDivisors, x := by
  let bs := pre a b c d w i j k l
  have valid : PrimeCoordinates (bs ++ ys) := by
    rw [show bs ++ ys = primeCoordinates m from coords.symm]
    exact ⟨fun z hz => (primeCoordinates_prime_pos hz).1,primeCoordinates_pairwise m⟩
  have num : number (bs ++ ys) = m := by rw [← coords]; exact primeCoordinates_prod hm.ne'
  have len : (ys ++ [(q,1)]).length ≤ 9 := by simp; omega
  obtain ⟨limit,possible⟩ := shape poss fit len
  obtain ⟨la,pa,ha,oa,hi',lb,pb,hb,ob,hj,lc,pc,hc,oc,hk,ld,pd,hd,od,hl,rest⟩ := fit
  have ok := getTable ha hb hc hd la (by omega) (by omega) (by omega) limit len possible
  have vp := primeCoordinates_left (xs := bs) (ys := ys) valid
  obtain ⟨cov,dense,nd,sub⟩ := baseCover vp ok hw hi' hj hk hl
  have sz : 4000000 ≤ number bs := by
    have f : TailFits 17 [(a,i),(b,j),(c,k),(d,l)] :=
      ⟨la,pa,ha,oa,hi',lb,pb,hb,ob,hj,lc,pc,hc,oc,hk,ld,pd,hd,od,hl,trivial⟩
    have h := Nat.mul_le_mul (Nat.le_self_pow (by omega : w ≠ 0) 7) (minimum_le f)
    exact le_trans (by decide +kernel : 4000000 ≤ 3*(7*minimum 17 4)) (Nat.mul_le_mul_left 3 h)
  have ratio : 4*number bs ≤ 3*divisorSum bs := by
    let xs : Coordinates := [(7,w),(a,i),(b,j),(c,k),(d,l)]
    have h := number_le_sigma xs
    change 4*(3*number xs) ≤ 3*(4*divisorSum xs)
    omega
  have size : number bs*number (ys ++ [(q,1)]) < 10^21 := by
    have z := number_append bs (ys ++ [(q,1)])
    rw [← z,← List.append_assoc,totalNumber,num,pow_one]
    exact bound
  have lift := liftTail (xs := bs) (ys := ys) sz ratio
    (many.imp_right fun h => ⟨.inl h,.inl (by omega)⟩) (by omega : 20 ≤ d+2) rest size
  have width : 2*106 ≤ ∑ x ∈ (number bs).properDivisors,x := by
    rw [properSum_of_validCoordinates vp]; omega
  have cover := knownTailLiftOk_sound valid (by decide : 0 < 106) (by decide : 0 < 10) width dense cov lift
  rw [num] at cover
  refine ⟨fun x hx h => cover x hx (Nat.le_sub_of_add_le h),?_⟩
  · have big : 3 ≤ number ys := by
      cases ys with
      | nil => simp at lo
      | cons z zs =>
        obtain ⟨p,e⟩ := z
        obtain ⟨le,_,_,_,he,tail⟩ := rest
        have pos := number_pos (fun x hx => tail_primes tail x (List.mem_append_left _ hx))
        exact (le_trans (by omega : 3 ≤ p) (Nat.le_self_pow he.ne' p)).trans (Nat.le_mul_of_pos_right _ pos)
    have rat := Nat.mul_le_mul ratio (number_le_sigma ys)
    have sz' := Nat.mul_le_mul sz big
    simp only [Nat.mul_assoc] at rat
    rw [← num,properSum_of_validCoordinates valid,number_append,divisorSum_append]
    omega

end LateSeven

open OddWeirdSubproblems LateSeven ArithmeticFunction Finset in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro m q small h5 h7 h11 h13 hm hq _ cop largest
  dsimp only
  intro bound ho _ proper h3n exc hole _ pos remaining
  exfalso
  have hm0 : 0 < m := by omega
  have hc : 5 ≤ (m*q).primeFactors.card := by
    by_contra! low
    exact exc (.inl (by omega))
  have high7 := largest 7 (Nat.mem_primeFactors.mpr ⟨by decide,h7,hm0.ne'⟩)
  have h3 : m.factorization 3 = 1 := by
    have div := Nat.prime_three.dvd_mul.mp h3n
    have ne : ¬ 3 ∣ q := fun h => by
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
      omega
    exact le_antisymm small ((Nat.prime_three.dvd_iff_one_le_factorization hm0.ne').mp (div.resolve_right ne))
  let w := m.factorization 7
  have hw : 1 ≤ w := ((show Nat.Prime 7 by decide).dvd_iff_one_le_factorization hm0.ne').mp h7
  obtain ⟨ts,coords,initial,fit⟩ := coordinates ho hq h3 h5 h7 h11 h13 hc largest
  let xs : Coordinates := (7,w)::ts
  change primeCoordinates m = (3,1)::xs at coords
  have valid : PrimeCoordinates ((3,1)::xs) := by
    rw [← coords]; exact ⟨fun z hz => (primeCoordinates_prime_pos hz).1,primeCoordinates_pairwise m⟩
  have num : number ((3,1)::xs) = m := by rw [← coords]; exact primeCoordinates_prod hm0.ne'
  have sumB : divisorSum ((3,1)::xs) = sigma 1 m := by rw [divisorSum_eq valid,num,sigma_one_apply]
  have num' : 3*number xs = m := num
  have sum' : 4*divisorSum xs = sigma 1 m := sumB
  have total : sigma 1 (m*q) = sigma 1 m*(q+1) := by
    have one := sigma_one_apply_prime_pow (i:=1) hq
    rw [← powerSum_eq_sum] at one
    rw [isMultiplicative_sigma.map_mul_of_coprime cop]
    simp [powerSum,Nat.add_comm] at one
    rw [one]
  have defB := proper m (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,by
    simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hm0⟩)
  have defS : sigma 1 m < 2*m := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at defB
    omega
  have abundant : 2*(m*q) < sigma 1 m*(q+1) := by rw [← total]; omega
  have cand : Candidate (3*number xs) (4*divisorSum xs) q 1 := by
    rw [num',sum']
    simpa [Candidate,powerSum,Nat.add_comm] using And.intro defS (And.intro bound abundant)
  have poss : Possible 3 4 3 (xs ++ [(q,1)]) := by
    unfold Possible
    rw [totalNumber,totalSigma,pow_one,← Nat.mul_assoc,num',Nat.mul_assoc 2,← Nat.mul_assoc 3,num',
      ← Nat.mul_assoc 4,sum']
    exact ⟨bound,by simpa [powerSum,Nat.add_comm] using abundant⟩
  have now : Possible 21 28 18 (ts ++ [(q,1)]) := peel poss (by decide : 1 < 7) le_rfl hw
  have len : 5 ≤ ts.length := by
    by_contra! h
    have f := feasible_of now (by decide) fit
    have none : ∀ r ∈ List.range 6, feasible 21 28 18 17 r = false := by decide +kernel
    rw [none _ (List.mem_range.mpr (by simp; omega))] at f
    contradiction
  have high : ts.length ≤ 11 := by
    by_contra! h
    have sz := (min_mono 17 (by decide) (show 13 ≤ (ts ++ [(q,1)]).length by simp; omega)).trans (minimum_le fit)
    exact now.1.not_ge (le_trans (by decide +kernel : 10^21 ≤ 21*minimum 17 13) (Nat.mul_le_mul_left 21 sz))
  have test : Checked ts.length := by
    interval_cases ts.length
    exacts [checked5,checked6,checked7,checked8,checked9,checked10,checked11]
  have good : (ts.length ≤ 6 → bounded ts) ∧ avoids m (sigma 1 m) q := by
    have search := test w hw ts rfl q 1 rfl fit
    simp only [xs,number_cons,divisorSum,List.map_cons,List.prod_cons,← Nat.mul_assoc] at cand num' sum'
    have ok := search cand
    change 4 * powerSum 7 w * divisorSum ts = sigma 1 m at sum'
    rw [num',sum'] at ok
    exact ⟨fun h => ok.1 (decide_eq_true h),ok.2⟩
  have diff : 2 ≤ 2*m-sigma 1 m := good.2.1
  have large : 106 ≤ sigma 1 (m*q) - 2*(m*q) := by
    rw [total]
    rcases good.2.2 with hi|rep
    · exact hi
    · exfalso
      apply hole
      rw [total]
      have h := cast_represented rep
      rw [Nat.cast_sub abundant.le] at h
      exact h
  dsimp only [xs] at coords poss
  match ts with
  | [] | [_] | [_,_] | [_,_,_] => simp at len
  | (a,i)::(b,j)::(c,k)::(d,l)::ys =>
    simp only [List.length_cons] at len high good
    have many : bounded ys ∨ 3 ≤ ys.length := by
      by_cases h : 3 ≤ ys.length
      · exact .inr h
      · exact .inl (good.1 (by omega)).2.2.2.2
    obtain ⟨cover,big⟩ := centered hw hm0 coords fit now bound (by omega) (by omega) many
    have enough : 2 ≤ (m:ℤ) - ∑ x ∈ m.properDivisors,(x:ℤ) := by
      rw [← Nat.cast_sum]
      have eq : sigma 1 m = (∑ x ∈ m.properDivisors,x)+m := by
        rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    have width : 2*106 ≤ ∑ x ∈ m.properDivisors,x := by omega
    have size : (2*107+1)*(2*106+8*107+8) ≤ ∑ x ∈ m.properDivisors,(x:ℤ) := by
      rw [← Nat.cast_sum]; omega
    have top := (remaining 106 107 (by decide) (by decide) size enough
      (fun _ hl hh => central_int cover hl hh) (fun _ hl hh => gap_int cover width hl hh)).1
    omega
