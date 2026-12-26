import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1

/-! The general forest enumeration and soundness argument are from the merged four-unit least-prime proof, with its original credits below. The certificates cover the twelve listed minima in the middle residual equation. -/
/-!
# Forest bounds for the exponent-eleven census of Erdős problem 1052

The census through `below_two` comes from `Erdos1052ElevenCensus.lean`.
The remaining forest bounds come from `RapidFourRemaining.lean` through
`coverage_bound`. Their state records whether 37 is present and the unused
factors of three. Both choices of side are covered.

The nine-prime normalization follows PR #41536 and @studer's six-prime balance
in PR #35627. The finite candidate and Mersenne arguments build on MatriX-'s
PR #42675 and @studer's prime-path inequalities. The upstream prime-source
lemmas are due to @adammcarter and @Dugongue. @npnelson and @huurou supplied
earlier numerical evidence for the exponent-eleven support restrictions.
The structural reduction identifying 19 and the two branches is PR #43647.

The source census targets Lean 4.33.1 and formal-conjectures commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
-/

namespace Core243Event
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(3^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*3^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*3^j := by
      have hpos : 0 < (2:Nat)^k*3^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*3^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(3^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,157]
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)

theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha

end Core243Event

namespace Core243Large

structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩

def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith

private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]

private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]

private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]

private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num
  ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))

end Core243Large

/-
# Transporting the exponent-eleven balance through the two finite searches

The initial cancellations are those of the R3 census. The remaining positive
three-adic valuations determine its initial partition. Erasing a chosen prime
updates that same partition and the exact integer balance.
-/
namespace OMA.ElevenPartitionStart
open Finset

def balance (a : ℕ) (T : Finset ℕ) : Prop :=
  (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T, p)

theorem present_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p ∈ S, (p+1)) = 2^(a+1)*2310687*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 5 := by
  classical
  dsimp only
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h, ← mul_prod_erase T (fun p : ℕ => p) h] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 19)
    calc
      19 * ((2^a+1)*2^22*(∏ p ∈ T.erase 37, (p+1))) =
          (2^a+1)*2^21*((37+1)*(∏ p ∈ T.erase 37, (p+1))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(37*(∏ p ∈ T.erase 37, p)) := bal
      _ = 19*(2^(a+1)*2310687*(∏ p ∈ T.erase 37, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h] at cost
    simpa only [show (37+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] using cost

theorem absent_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p ∈ S, (p+1)) = 2^(a+1)*282007899*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 4 := by
  classical
  dsimp only
  have still31 : 31 ∈ T.erase 23 := mem_erase.mpr ⟨by decide,h31⟩
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h23, ← mul_prod_erase T (fun p : ℕ => p) h23,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p+1) still31,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p) still31] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*((2^a+1)*2^29*(∏ p ∈ (T.erase 23).erase 31, (p+1))) =
          (2^a+1)*2^21*((23+1)*((31+1)*(∏ p ∈ (T.erase 23).erase 31, (p+1)))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(23*(31*(∏ p ∈ (T.erase 23).erase 31, p))) := bal
      _ = 3*(2^(a+1)*282007899*(∏ p ∈ (T.erase 23).erase 31, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h23,
      ← add_sum_erase (T.erase 23) (fun p : ℕ => (p+1).factorization 3) still31] at cost
    simp only [show (23+1 : ℕ).factorization 3 = 1 by decide +kernel,
      show (31+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] at cost
    omega
end OMA.ElevenPartitionStart

namespace OMA.ElevenPartitionBridge
open Finset

abbrev cost (p : ℕ) := (p+1).factorization 3

def count (S : Finset ℕ) (j : ℕ) := (S.filter (fun p => cost p = j)).card

structure Pattern where
  ones : ℕ
  twos : ℕ
  threes : ℕ
  fours : ℕ
  fives : ℕ
deriving DecidableEq

def partition (S : Finset ℕ) : Pattern :=
  ⟨count S 1,count S 2,count S 3,count S 4,count S 5⟩

def value (p : Pattern) := p.ones + 2*p.twos + 3*p.threes + 4*p.fours + 5*p.fives

/-- The entries count parts of size one through five, in that order. -/
def presentPatterns : List Pattern :=
  [⟨0,0,0,0,1⟩, ⟨1,0,0,1,0⟩, ⟨0,1,1,0,0⟩, ⟨2,0,1,0,0⟩,
   ⟨1,2,0,0,0⟩, ⟨3,1,0,0,0⟩, ⟨5,0,0,0,0⟩]

def absentPatterns : List Pattern :=
  [⟨0,0,0,1,0⟩, ⟨1,0,1,0,0⟩, ⟨0,2,0,0,0⟩, ⟨2,1,0,0,0⟩, ⟨4,0,0,0,0⟩]

theorem count_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (j : ℕ) :
    count (insert p S) j = count S j + if cost p = j then 1 else 0 := by
  classical
  by_cases e : cost p = j <;> simp [count,filter_insert,e,hp]

theorem partition_value (S : Finset ℕ) (small : ∀ p ∈ S, cost p ≤ 5) :
    value (partition S) = ∑ p ∈ S,cost p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [value,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    simp only [value,partition] at ih' ⊢
    rw [sum_insert hp, ← ih']
    simp only [count_insert hp]
    rcases cases with h|h|h|h|h|h <;> simp [h] <;> omega

private theorem five {p : Pattern} (hv : value p = 5) : p ∈ presentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 5 at hv
  simp only [presentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hy : 0 < y
  · left; omega
  by_cases hx : 0 < x
  · right; left; omega
  by_cases hw : 0 < w
  · by_cases h : 0 < v
    · right; right; left; omega
    · right; right; right; left; omega
  by_cases hv2 : v = 2
  · right; right; right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; omega

private theorem four {p : Pattern} (hv : value p = 4) : p ∈ absentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 4 at hv
  simp only [absentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hx : 0 < x
  · left; omega
  by_cases hw : 0 < w
  · right; left; omega
  by_cases hv2 : v = 2
  · right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; left; omega
  · right; right; right; right; omega

theorem bounded_cost {S : Finset ℕ} (h : ∑ p∈S,cost p ≤ 5) :
    ∀ p ∈ S, cost p ≤ 5 := by
  intro p hp
  exact (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans h

/-- Every actual normalized solution starts in one of the seven 37-present jobs. -/
theorem present {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*2310687*(∏ p∈S,p) ∧
    partition S ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h
  exact ⟨eq,five ((partition_value _ (bounded_cost sum.le)).trans sum)⟩

/-- Every actual normalized solution in the 37-absent case starts in one of the five jobs. -/
theorem absent {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p∈S,(p+1)) = 2^(a+1)*282007899*(∏ p∈S,p) ∧
    partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  exact ⟨eq,four ((partition_value _ (bounded_cost (sum.le.trans (by decide)))).trans sum)⟩

/-- An actual positive cost is always admitted by its partition slot. -/
theorem count_pos {S : Finset ℕ} {p : ℕ} (hp : p∈S) : 0 < count S (cost p) := by
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

/-- Erasing one prime updates every slot exactly, including repeated costs. -/
theorem erase_count {S : Finset ℕ} {p : ℕ} (hp : p∈S) (j : ℕ) :
    count (S.erase p) j = count S j - if cost p=j then 1 else 0 := by
  have he := count_insert (Finset.notMem_erase p S) j
  rw [Finset.insert_erase hp] at he
  omega

/-- This is the exact integer update in the C++ visit loop, conditional on
the independently verified successor shape and positive odd divisor. -/
theorem erase_balance {S : Finset ℕ} {p a z k D d : ℕ} (hp : p∈S)
    (shape : p+1 = 2^k*d) (dpos : 0<d) (div : d∣D)
    (bal : (2^a+1)*2^z*(∏ q∈S,(q+1)) = 2^(a+1)*D*(∏ q∈S,q)) :
    (2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1)) =
      2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q) := by
  rw [← mul_prod_erase S (fun q : ℕ => q+1) hp, ← mul_prod_erase S (fun q : ℕ => q) hp] at bal
  have D_eq := Nat.div_mul_cancel div
  apply Nat.eq_of_mul_eq_mul_left dpos
  calc
    d*((2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1))) =
      (2^a+1)*2^z*((p+1)*(∏ q∈S.erase p,(q+1))) := by rw [shape,pow_add]; ring
    _ = 2^(a+1)*D*(p*(∏ q∈S.erase p,q)) := bal
    _ = 2^(a+1)*((D/d)*d)*(p*(∏ q∈S.erase p,q)) := by rw [D_eq]
    _ = d*(2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q)) := by ring


end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- The simple factors consumed by this successor. -/
def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

/-- The search can preload 37, or 19,23,31, before starting at 4. No order
assumption between already open primes and future primes is required. -/
theorem least_consumes_open {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (least : ∀ q∈S,p≤q) (pr : p.Prime) (p5 : 5≤p)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S) :
    used p ⊆ O := by
  intro c hc
  obtain ⟨prime,c2,c3,div⟩ := used_iff.mp hc
  rcases mem_union.mp (children p hp c prime c2 c3 div) with old|future
  · exact old
  · have small := two_mul_le prime c2 pr (by omega) div
    have := least c future
    omega

/-- Squarefreeness of the odd factors other than 3 gives the exact
candidate shape, including the case with no simple factors. -/
theorem candidate_shape {p : ℕ}
    (square : ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c ∣ p+1) :
    p+1 = 2^(p+1).factorization 2 * 3^(cost p) * ∏ c∈used p,c := by
  classical
  let f := fun c : ℕ => c^(p+1).factorization c
  have all : (p+1).primeFactors ⊆ insert 2 (insert 3 (used p)) := by
    intro c hc
    by_cases e : c=2
    · simp [e]
    by_cases t : c=3
    · simp [t]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨t,mem_erase.mpr ⟨e,hc⟩⟩))
  have same : ∏ c∈(p+1).primeFactors,f c = ∏ c∈insert 2 (insert 3 (used p)),f c := by
    apply Finset.prod_subset all
    intro c _ hn
    have zero : (p+1).factorization c=0 := Finsupp.notMem_support_iff.mp hn
    simp [f,zero]
  have first : 2 ∉ insert 3 (used p) := by simp [used]
  have second : 3 ∉ used p := by simp [used]
  have unweighted : ∏ c∈used p,f c = ∏ c∈used p,c := by
    apply prod_congr rfl
    intro c hc
    obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
    have positive := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    have less : (p+1).factorization c < 2 := by
      by_contra! h
      have dbl := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr h
      exact square c pr c2 c3 (by simpa only [pow_two] using dbl)
    simp [f,show (p+1).factorization c=1 by omega]
  calc
    p+1 = ∏ c∈(p+1).primeFactors,f c := Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ c∈insert 2 (insert 3 (used p)),f c := same
    _ = _ := by rw [prod_insert first,prod_insert second,unweighted]; simp [f,cost,mul_assoc]

/-- Erasing a chosen supplier removes each simple factor it consumed from
the open set. Unique supply prevents any remaining successor from using it. -/
theorem remaining_children {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S)
    (unique : ∀ q∈S, ∀ r∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∣r+1 → q=r) :
    ∀ q∈S.erase p, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 →
      c∈insert p (O \ used p) ∪ S.erase p := by
  intro q hq c prime c2 c3 dv
  obtain ⟨ne,hs⟩ := mem_erase.mp hq
  rcases mem_union.mp (children q hs c prime c2 c3 dv) with old|future
  · refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨old,?_⟩))
    intro hu
    exact ne (unique q hs p hp c prime c2 c3 dv (used_iff.mp hu).2.2.2)
  · by_cases e : c=p
    · exact mem_union_left _ (mem_insert.mpr (Or.inl e))
    · exact mem_union_right _ (mem_erase.mpr ⟨e,future⟩)

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def denominator (b : ℕ) (O : Finset ℕ) := 257*3^b*(∏ c∈O,c)
def oddPart (p : ℕ) := 3^(cost p)*(∏ c∈used p,c)

theorem oddPart_pos (p : ℕ) : 0 < oddPart p :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun c hc => (used_iff.mp hc).1.pos)

/-- The exact division in the implementation is justified by the product
of the current open primes and the remaining three-adic budget. -/
theorem denominator_step {O : Finset ℕ} {p b : ℕ} (sub : used p ⊆ O)
    (fresh : p ∉ O) (budget : cost p ≤ b) :
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) := by
  have hp : 3^b = 3^(b-cost p)*3^(cost p) := by rw [←pow_add,Nat.sub_add_cancel budget]
  have hs : (∏ c∈O \ used p,c)*(∏ c∈used p,c) = ∏ c∈O,c := Finset.prod_sdiff sub
  have eq : denominator b O = denominator (b-cost p) (O \ used p)*oddPart p := by
    unfold denominator oddPart
    rw [←hs,hp]
    ring
  refine ⟨⟨_,eq.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.mul_div_cancel _ (oddPart_pos p)]
  have fn : p∉O \ used p := fun h => fresh (mem_sdiff.mp h).1
  simp only [denominator,prod_insert fn]
  ring

def recipients (x : Pattern) := x.ones+x.twos+x.threes+x.fours+x.fives

/-- This identifies the number of paths charged by the C++ horizon to the
number of positive three-adic recipients in the actual remaining set. -/
theorem recipient_count (S : Finset ℕ) (small : ∀ p∈S,cost p ≤ 5) :
    recipients (partition S) = (S.filter (fun p => 3∣p+1)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [recipients,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    have hd : 3∣p+1 ↔ 0<cost p := ⟨Nat.prime_three.factorization_pos_of_dvd (by omega),
      fun v => Nat.dvd_of_factorization_pos v.ne'⟩
    simp only [recipients,partition] at ih' ⊢
    simp only [count_insert hp,filter_insert]
    by_cases v : 3∣p+1
    · have pos := hd.mp v
      simp [v,hp,←ih']
      rcases cases with h|h|h|h|h|h <;> simp [h] at * <;> omega
    · have zero : cost p=0 := by have hn := mt hd.mpr v; omega
      simp [v,zero,ih']

theorem listed_once : presentPatterns.Nodup ∧ absentPatterns.Nodup := by decide

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- Every state records the unexpanded actual prime set. The integer equation,
rather than the output of an external program, constrains each transition. -/
structure State (a z b : ℕ) (O S : Finset ℕ) : Prop where
  old : ∀ r∈O,r.Prime ∧ 5≤r
  future : ∀ r∈S,r.Prime ∧ 5≤r
  disjoint : Disjoint O S
  no257 : ∀ r∈S,¬257∣r+1
  total : ∑ r∈S,cost r = b
  balance : (2^a+1)*2^z*(∏ r∈S,(r+1)) = 2^(a+1)*denominator b O*(∏ r∈S,r)

private theorem ordinary_budget {a z b c : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (c257 : c≠257) :
    ∑ r∈S,(r+1).factorization c ≤ if c∈O∪S then 1 else 0 := by
  let P := O∪S
  have primes (r : ℕ) (hr : r∈P) : r.Prime := by
    rcases mem_union.mp hr with ho|hs
    · exact (state.old r ho).1
    · exact (state.future r hs).1
  have prodpos : (∏ r∈P,r) ≠ 0 := (Finset.prod_pos (fun r hr => (primes r hr).pos)).ne'
  have incpos : (∏ r∈S,(r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have countP : (∏ r∈P,r).factorization c = if c∈P then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun r hr => (primes r hr).ne_zero)]
    calc
      _ = ∑ r∈P, if r=c then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [(primes r hr).factorization,Finsupp.single_apply,eq_comm]
      _ = _ := by simp
  have nodiv : ¬c ∣ 2^(a+1)*257*3^b := by
    intro dv
    rcases pr.dvd_mul.mp dv with v|v
    · rcases pr.dvd_mul.mp v with t|t
      · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))
      · exact c257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp t)
    · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow v))
  have eq : (2^a+1)*2^z*(∏ r∈S,(r+1)) = (2^(a+1)*257*3^b)*(∏ r∈P,r) := by
    rw [state.balance,show (∏r∈P,r)=(∏r∈O,r)*(∏r∈S,r) from prod_union state.disjoint]
    unfold denominator
    ring
  have valuations := congrArg (fun x : ℕ => x.factorization c) eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*2^z≠0) incpos,
    Nat.factorization_mul (by positivity : 2^(a+1)*257*3^b≠0) prodpos,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nodiv,
    zero_add,countP,Nat.factorization_prod_apply (fun _ _ => by omega)] at valuations
  change _ ≤ if c∈P then 1 else 0
  omega

/-- The right side of the exact state equation contains every open or future
ordinary prime just once. This rules out both repeated use and squares. -/
theorem graph {a z b : ℕ} {O S : Finset ℕ} (state : State a z b O S) :
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∈O∪S) ∧
    (∀ p∈S, ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∣q+1 → p=q) ∧
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c∣p+1) := by
  have one {c p : ℕ} (hp : p∈S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (dv : c∣p+1) :=
    ordinary_budget state pr c2 c3 (fun he => state.no257 p hp (he ▸ dv))
  have bound {c p : ℕ} (hp : p∈S) : (p+1).factorization c ≤ ∑ r∈S,(r+1).factorization c :=
    Finset.single_le_sum (f := fun r => (r+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  refine ⟨?_,?_,?_⟩
  · intro p hp c pr c2 c3 dv
    by_contra hn
    have l := one hp pr c2 c3 dv
    have h := bound (c:=c) hp
    have pos := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    rw [if_neg hn] at l
    omega
  · intro p hp q hq c pr c2 c3 vp vq
    by_contra hn
    have l := one hp pr c2 c3 vp
    have ppos := pr.factorization_pos_of_dvd (by omega : p+1≠0) vp
    have qpos := pr.factorization_pos_of_dvd (by omega : q+1≠0) vq
    have erased := Finset.single_le_sum (f := fun r => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm hn,hq⟩ : q ∈ S.erase p)
    rw [← add_sum_erase S (fun r => (r+1).factorization c) hp] at l
    split at l <;> omega
  · intro p hp c pr c2 c3 sq
    have l := one hp pr c2 c3 ((dvd_mul_right c c).trans sq)
    have h := bound (c:=c) hp
    have high := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
      (show c^2 ∣ p+1 by simpa only [pow_two] using sq)
    split at l <;> omega

theorem advance {a z b p : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (hp : p∈S) (least : ∀ q∈S,p≤q) :
    0<(p+1).factorization 2 ∧
    used p ⊆ O ∧
    p+1 = 2^(p+1).factorization 2 * oddPart p ∧
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
    State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) := by
  obtain ⟨closure,_,sq⟩ := graph state
  obtain ⟨pr,p5⟩ := state.future p hp
  have odd := (pr.eq_two_or_odd).resolve_left (by omega)
  have even : 2∣p+1 := by omega
  have two := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have sub := least_consumes_open hp least pr p5 closure
  have shape : p+1 = 2^(p+1).factorization 2 * oddPart p := by
    simpa only [oddPart,mul_assoc] using candidate_shape (sq p hp)
  have cb := (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  obtain ⟨div,dstep⟩ := denominator_step sub (fun ho => Finset.disjoint_left.mp state.disjoint ho hp) cb
  have next := erase_balance hp shape (oddPart_pos p) div state.balance
  rw [dstep] at next
  refine ⟨two,sub,shape,div,dstep,?_,?_,?_,?_,?_,next⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|ho
    · exact state.future _ hp
    · exact state.old _ (mem_sdiff.mp ho).1
  · exact fun q hq => state.future q (mem_of_mem_erase hq)
  · apply Finset.disjoint_left.mpr
    intro q old future
    rcases mem_insert.mp old with rfl|ho
    · exact (mem_erase.mp future).1 rfl
    · exact Finset.disjoint_left.mp state.disjoint (mem_sdiff.mp ho).1 (mem_of_mem_erase future)
  · exact fun q hq => state.no257 q (mem_of_mem_erase hq)
  · have h := state.total
    rw [← add_sum_erase S cost hp] at h
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

abbrev InitialPrime (T : Finset ℕ) :=
  ∀ p∈T,p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ)

private theorem initial_prime {T : Finset ℕ} (h : InitialPrime T) {p : ℕ} (hp : p∈T) :
    p.Prime ∧ 5 ≤ p := by
  obtain ⟨pr,n2,excluded⟩ := h p hp
  have n3 : p≠3 := fun he => excluded (by rw [he]; decide)
  have n4 : p≠4 := fun he => (by have hh : (4:ℕ).Prime := he ▸ pr; norm_num at hh)
  exact ⟨pr,by have := pr.two_le; omega⟩

theorem present_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    State a 22 5 {37} (T.erase 37) ∧ partition (T.erase 37) ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h37
  refine ⟨⟨?_,fun p hp => initial_prime h (mem_of_mem_erase hp),?_,
    fun p hp => no257 p (mem_of_mem_erase hp),sum,?_⟩,(present bal budget h37).2⟩
  · intro p hp
    have := mem_singleton.mp hp
    subst p; decide
  · simp
  · simpa only [show denominator 5 {37}=2310687 by decide] using eq

theorem absent_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    State a 29 4 {19,23,31} S ∧ partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  let S := (T.erase 23).erase 31
  have inc : S⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  refine ⟨⟨?_,fun _ hp => initial_prime h (inc hp),?_,fun p hp => no257 p (inc hp),sum,?_⟩,
    (absent bal budget h23 h31).2⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  · apply Finset.disjoint_left.mpr
    intro p ho hf
    simp only [mem_insert,mem_singleton] at ho
    rcases ho with rfl|rfl|rfl
    · exact (h 19 (inc hf)).2.2 (by decide)
    · exact (mem_erase.mp (mem_of_mem_erase hf)).1 rfl
    · exact (mem_erase.mp hf).1 rfl
  · simpa only [show denominator 4 {19,23,31}=282007899 by decide] using eq

/-- An empty actual remainder necessarily triggers the recorded exact-terminal
condition. The census requires the count of such terminal hits to be zero. -/
theorem terminal {a z b : ℕ} {O : Finset ℕ} (ha : 0<a) (state : State a z b O ∅) :
    b=0 ∧ z=a+1 ∧ denominator b O=2^a+1 ∧ 2*denominator b O-2^z=2 := by
  have bzero : b=0 := by simpa using state.total.symm
  have nodvd : ¬2 ∣ denominator b O := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with v|v
    · rcases Nat.prime_two.dvd_mul.mp v with w|w
      · exact (by decide : ¬2∣257) w
      · exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow w)
    · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp v
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (state.old p hp).1).mp dv
      have := (state.old p hp).2
      omega
  have E : (2^a+1)*2^z=2^(a+1)*denominator b O := by simpa using state.balance
  have nodvd1 : ¬2∣2^a+1 := by
    have even : 2∣(2:ℕ)^a := dvd_pow_self _ (by omega)
    omega
  have hd : denominator b O≠0 := fun he => nodvd (by simp [he])
  have val := congrArg (fun n : ℕ => n.factorization 2) E
  simp [Nat.factorization_mul (show 2^a+1≠0 by omega) (show (2:ℕ)^z≠0 by positivity),
    Nat.factorization_mul (show (2:ℕ)^(a+1)≠0 by positivity) hd,
    Nat.factorization_eq_zero_of_not_dvd nodvd1,Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_pow,Nat.prime_two.factorization] at val
  have zeq : z=a+1 := val
  rw [zeq,mul_comm (2^a+1)] at E
  have deq : denominator b O = 2^a+1 := (Nat.eq_of_mul_eq_mul_left (by positivity) E).symm
  refine ⟨bzero,zeq,deq,?_⟩
  rw [zeq,deq,pow_succ]
  omega

end OMA.ElevenPartitionBridge

namespace ElevenCensusState

def W (p : ℕ) : ℚ := ((p:ℚ)+1)/p
theorem lower_prime (N D p : ℕ) (upper : N*(p+1)<2*D*p) :
    N/(2*D-N)<p := by
  have same : N<2*D := by
    by_contra! rev
    have := Nat.mul_le_mul_right p rev
    nlinarith
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt same)).mpr
  rw [Nat.mul_sub]
  have bound : p*N+N<p*(2*D) := by nlinarith only [upper]
  omega
theorem from_integer_balance (H V N D : ℕ) (T : Finset ℕ) (le : H≤V) (hd : 0<D)
    (positive : ∀ p∈T, 0<p)
    (balance : (V+1)*N*(∏ p∈T, (p+1)) = 2*V*D*(∏ p∈T, p)) :
    2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ (N:ℚ)*∏ p∈T, W p ∧
    (N:ℚ)*∏ p∈T, W p < 2*D := by
  let A : ℚ := ∏p∈T, ((p:ℚ)+1)
  let B : ℚ := ∏p∈T, (p:ℚ)
  have hB : 0<B := Finset.prod_pos (fun p hp => by exact_mod_cast positive p hp)
  have bal : ((V:ℚ)+1)*N*A = 2*V*D*B := by
    have cast := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at cast
    exact cast
  have exact : (N:ℚ)*∏p∈T, W p = 2*(V:ℚ)*D/((V:ℚ)+1) := by
    change (N:ℚ)*∏p∈T, (((p:ℚ)+1)/(p:ℚ)) = _
    rw [Finset.prod_div_distrib]
    change (N:ℚ)*(A/B) = _
    apply (eq_div_iff (by positivity : (V:ℚ)+1≠0)).mpr
    apply (mul_left_inj' (ne_of_gt hB)).mp
    field_simp [ne_of_gt hB]
    linarith only [bal,show (N:ℚ)*A*((V:ℚ)+1) = ((V:ℚ)+1)*N*A by ring]
  rw [exact]
  have hD : (0:ℚ)<D := by exact_mod_cast hd
  have hle : (H:ℚ)≤V := by exact_mod_cast le
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hle hD.le]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
end ElevenCensusState

/- Candidate-specific path inequality for the exponent-eleven census. The underlying
finite path argument is adapted from MatriX- (PR #42675), using @studer's path_bound.
The open set need not be a prefix of the complete ordered support. -/
namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega

/-- Once every possible supplier of an open prime r has been proved at least L r,
its remaining path costs at most BW (L r). All other paths start at Mersenne
primes or primes with successor supported on two and three. -/
theorem weight_by_roots (O T : Finset ℕ) (L : ℕ → ℕ) (smooth mers : ℚ)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
        c ∣ p+1 → c ∣ p'+1 → p = p')
    (hL : ∀ r ∈ O, 2 ≤ L r)
    (hsupplier : ∀ r ∈ O, ∀ p ∈ T, r ∣ p+1 → L r ≤ p)
    (hsmooth : ∀ R ⊆ T, (∀ p ∈ R, 3 ∣ p+1 ∧ ∃ k j : ℕ, p+1 = 2^k*3^j) →
        ∏ p ∈ R, BW p ≤ smooth)
    (hmers : ∀ R ⊆ T, (∀ p ∈ R, ∃ k : ℕ, p+1 = 2^k) →
        ∏ p ∈ R, BW p ≤ mers) :
    (∏ p ∈ T, AW p) ≤ (∏ r ∈ O, BW (L r)) * (smooth * mers) := by
  classical
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (L p) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (hT p hp).2
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact hchildren p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (L p) else BW p
      rw [if_pos ho]
      have hb := bw_ge (hL p ho)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (hT p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact hunique p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (hT p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (L (g p)) from if_pos hco]
        have hmax : L (g p) ≤ p := hsupplier _ hco _ ht (hg p).1
        exact mul_le_mul_of_nonneg_left (B_anti (hL _ hco) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (L p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (L p)) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR

  have hb3 : (∏ p ∈ R3, BW p) ≤ smooth := by
    apply hsmooth R3 hR3
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    refine ⟨(Finset.mem_filter.mp hp).2, two_pow_mul_pow_of_odd_primes_eq (by omega) ?_⟩
    intro c hc hc2 hd
    simpa using (hg p).2.1 hg1 c hc hc2 hd
  have hbM : (∏ p ∈ RM, BW p) ≤ mers := by
    apply hmers RM hRM
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    have h3 := (Finset.mem_filter.mp hp).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have hc3 : c = 3 := by simpa using (hg p).2.1 hg1 c hc hc2 hd
    exact h3 (hc3 ▸ hd)
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hRM hp)).2; omega)).le)
  have hsmoothnonneg : 0 ≤ smooth := by
    apply le_trans _ hb3
    exact Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hR3 hp)).2; omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ smooth * mers := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg hsmoothnonneg
  exact hTbound.trans (mul_le_mul_of_nonneg_left hRcap
    (Finset.prod_nonneg (fun p hp => (bw_pos (hL p hp)).le)))

/-- Bound the contribution of at most this many distinct roots in one valuation class,
using its smallest eligible candidate values and a common bound for the rest. -/
def rootCap (floor : ℕ) : ℕ → List ℕ → ℚ
  | 0, _ => 1
  | b+1, [] => BW floor ^ (b+1)
  | b+1, y::ys => BW y * rootCap floor b ys

private theorem rootCap_one {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ)
    (he : ∀ p ∈ es, 2 ≤ p) : 1 ≤ rootCap floor b es := by
  induction b generalizing es with
  | zero => simp [rootCap]
  | succ b ih =>
    cases es with
    | nil => exact one_le_pow₀ (bw_ge hf)
    | cons y ys =>
      exact one_le_mul_of_one_le_of_one_le (bw_ge (he y (by simp)))
        (ih ys (fun p hp => he p (by simp [hp])))

theorem rootCap_sound {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ) (R : Finset ℕ)
    (he : ∀ p ∈ es, 2 ≤ p ∧ p ≤ floor) (horder : es.Pairwise (· ≤ ·))
    (hcard : R.card ≤ b) (hcover : ∀ p ∈ R, p ∈ es ∨ floor ≤ p) :
    ∏ p ∈ R, BW p ≤ rootCap floor b es := by
  classical
  induction b generalizing es R with
  | zero =>
    have hr : R = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hr,rootCap]
  | succ b ih =>
    cases es with
    | nil =>
      apply prod_le_pow_of_card (bw_ge hf) _ hcard
      intro q hq
      have hh : floor ≤ q := by simpa using hcover q hq
      exact ⟨(bw_pos (hf.trans hh)).le, B_anti hf hh⟩
    | cons y ys =>
      have hy := he y (by simp)
      have hys : ∀ t ∈ ys, 2 ≤ t ∧ t ≤ floor := fun t ht => he t (by simp [ht])
      obtain ⟨hord,htail⟩ := List.pairwise_cons.mp horder
      by_cases hnon : R.Nonempty
      · obtain ⟨q,hq,hpick⟩ : ∃ q ∈ R, y ∈ R → q = y := by
          by_cases h : y ∈ R
          · exact ⟨y,h,fun _ => rfl⟩
          · obtain ⟨q,hq⟩ := hnon
            exact ⟨q,hq,fun hyR => (h hyR).elim⟩
        have hyq : y ≤ q := by
          rcases hcover q hq with h | hfar
          · rcases List.mem_cons.mp h with eq | ht
            · exact le_of_eq eq.symm
            · exact hord _ ht
          · exact hy.2.trans hfar
        have hnext := ih ys (R.erase q) hys htail (by
          rw [Finset.card_erase_of_mem hq]; omega) (by
          intro p hp
          obtain ⟨hne,hpr⟩ := Finset.mem_erase.mp hp
          rcases hcover p hpr with hi | hfar
          · rcases List.mem_cons.mp hi with hy' | ht
            · subst p
              exact (hne (hpick hpr).symm).elim
            · exact Or.inl ht
          · exact Or.inr hfar)
        rw [← Finset.mul_prod_erase R BW hq]
        apply mul_le_mul (B_anti hy.1 hyq) hnext _ (bw_pos hy.1).le
        apply Finset.prod_nonneg
        intro p hp
        rcases hcover p (Finset.mem_of_mem_erase hp) with hh | hh
        · exact (bw_pos (he p hh).1).le
        · exact (bw_pos (hf.trans hh)).le
      · have hr : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
        rw [hr, Finset.prod_empty]
        exact rootCap_one hf _ _ fun p hp => (he p hp).1


end ElevenForest

namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem geometric_far_weight (O T : Finset ℕ) (C b : ℕ) (c4 : 4≤C)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b) (far : ∀ p ∈ T, C<p) :
    (∏ p ∈ T, AW p) ≤ (((C:ℚ)+2)/(C:ℚ))^(O.card+b) * (((C:ℚ)+1)/((C:ℚ)-3)) := by
  classical
  let X := C+1
  let M := ((C:ℚ)+1)/((C:ℚ)-3)
  have x2 : 2≤X := by dsimp [X]; omega
  have graph := weight_by_roots O T (fun _ => X) ((BW X)^b) M hO hT hdis hchildren hunique
    (fun _ _ => x2) (fun _ _ p hp _ => by have := far p hp; dsimp [X]; omega) (by
      intro R hr smooth
      apply prod_le_pow_of_card (bw_ge x2)
      · intro p hp
        have hle : X≤p := by have := far p (hr hp); dsimp [X]; omega
        exact ⟨(bw_pos (x2.trans hle)).le,B_anti x2 hle⟩
      · refine (Finset.card_le_card ?_).trans hcost
        intro p hp
        exact Finset.mem_filter.mpr ⟨hr hp,(smooth p hp).1⟩) (by
      intro R hr mers
      apply tail_bound R.card R C rfl c4 (fun p hp => (far p (hr hp)).le)
      intro p hp q hq lt
      obtain ⟨k,hk⟩ := mers p hp
      obtain ⟨l,hl⟩ := mers q hq
      have kl : k<l := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
        omega
      have pw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k+1≤l)
      rw [pow_succ] at pw
      omega)
  have bval : BW X = ((C:ℚ)+2)/(C:ℚ) := by
    unfold BW X
    push_cast
    congr 1 <;> ring
  simpa only [Finset.prod_const, bval, ←mul_assoc, ←pow_add, M] using graph

end ElevenForest

/- The integer horizon in the exponent-eleven partition search. -/
namespace ElevenHorizon

def horizon (H D N h : ℕ) : ℕ :=
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  (A+G-1)/G+1

theorem horizon_mul (H D N h : ℕ) (hg : (H+1)*N < 2*H*D) :
    (2*h+4)*(2*H*D) < (horizon H D N h + 1)*(2*H*D - (H+1)*N) := by
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  have pos : 0<G := Nat.sub_pos_of_lt hg
  have hle : A ≤ A+G-1 := by omega
  have hdiv : A/G ≤ (A+G-1)/G := Nat.div_le_div_right hle
  have hlt : A < G*(A/G+1) := Nat.lt_mul_div_succ _ pos
  change A < ((A+G-1)/G+1+1)*G
  rw [Nat.mul_comm _ G]
  exact hlt.trans_le (Nat.mul_le_mul_left G (by omega))

theorem path_cap (X : ℚ) (h : ℕ) (hx : 4<X) :
    (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h ≤ X-4 := by
  have step (A : ℚ) (ha : 0≤A) : (X-A-2)*((X+1)/(X-1)) ≤ X-A := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<X-1)).mpr
    nlinarith
  have hp : 0≤(X+1)/(X-1) := div_nonneg (by linarith) (by linarith)
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = ((X-(2*(h:ℚ)+4)-2)*((X+1)/(X-1)))*((X+1)/(X-1))^h := by ring
      _ ≤ (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h :=
        mul_le_mul_of_nonneg_right (step _ (by positivity)) (pow_nonneg hp _)
      _ ≤ X-4 := ih

theorem no_solution_beyond (H D N h : ℕ) (hd : 0<D) (hH : 0<H) (hn : 0<N)
    (gap : (H+1)*N < 2*H*D) (W : ℚ)
    (hcap : let X : ℚ := horizon H D N h+1
        W ≤ ((X+1)/(X-1))^h * (X/(X-4))) :
    (N:ℚ)*W < 2*D*(H:ℚ)/((H:ℚ)+1) := by
  let X : ℚ := (horizon H D N h : ℚ)+1
  let A : ℚ := 2*(h:ℚ)+4
  let B : ℚ := 2*(H:ℚ)*(D:ℚ)
  let Y : ℚ := ((H:ℚ)+1)*(N:ℚ)
  have hx : 0<X := by dsimp [X]; positivity
  have hy : 0<Y := by dsimp [Y]; positivity
  have hb : 0<B := by dsimp [B]; positivity
  have hh := horizon_mul H D N h gap
  have cast : (2*(h:ℚ)+4)*(2*(H:ℚ)*D) < ((horizon H D N h:ℚ)+1)*((2*(H:ℚ)*D)-((H:ℚ)+1)*N) := by
    have hh' : (((2*h+4)*(2*H*D) : ℕ) : ℚ) <
      (((horizon H D N h+1)*(2*H*D-(H+1)*N) : ℕ) : ℚ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub gap.le] at hh'
    exact hh'
  have gap' : A*B < X*(B-Y) := cast
  have xy : X*Y>0 := mul_pos hx hy
  have hab : A*B < X*B := by nlinarith only [gap',xy]
  have xa : A < X := (mul_lt_mul_iff_left₀ hb).mp hab
  have ax4 : 4≤A := by dsimp [A]; linarith [show (0:ℚ) ≤ (h:ℚ) by positivity]
  have x4 : 4<X := ax4.trans_lt xa
  have cp : (X-A)*((X+1)/(X-1))^h ≤ X-4 := path_cap X h x4
  have wpre : W ≤ ((X+1)/(X-1))^h * (X/(X-4)) := hcap
  have wp : (X-A)*W ≤ X := calc
    _ ≤ (X-A)*(((X+1)/(X-1))^h*(X/(X-4))) := mul_le_mul_of_nonneg_left wpre (sub_nonneg.mpr xa.le)
    _ = ((X-A)*((X+1)/(X-1))^h)*(X/(X-4)) := (mul_assoc _ _ _).symm
    _ ≤ (X-4)*(X/(X-4)) := mul_le_mul_of_nonneg_right cp (div_nonneg hx.le (by linarith))
    _ = X := by field_simp [ne_of_gt (sub_pos.mpr x4)]
  have help := mul_le_mul_of_nonneg_left wp hy.le
  have cmp : (Y*W)*(X-A) < B*(X-A) := by nlinarith only [gap',help]
  have final : Y*W < B := (mul_lt_mul_iff_left₀ (sub_pos.mpr xa)).mp cmp
  apply (lt_div_iff₀ (by positivity : 0<(H:ℚ)+1)).mpr
  dsimp [Y,B] at final
  linarith only [final,show (N:ℚ)*W*((H:ℚ)+1) = ((H:ℚ)+1)*N*W by ring,
    show 2*(D:ℚ)*(H:ℚ) = 2*(H:ℚ)*D by ring]

end ElevenHorizon

/- The dyadic Mersenne tail used in the whole-branch integer census. -/
namespace Core243Large
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def dyadicCeiling (x : ℕ) := 2^((x+1).log2+1)

def mtDynamic (x : ℕ) : Frac :=
  if x<2^61-1 then mt x else ⟨dyadicCeiling x,dyadicCeiling x-4⟩

private theorem ceiling_ge {x : ℕ} (h : ¬x<2^61-1) : 8≤dyadicCeiling x := by
  have hx : 2^3≤x+1 := by omega
  have ht : 3≤(x+1).log2 := (Nat.le_log2 (by omega)).mpr hx
  exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤(x+1).log2+1)

theorem dynamic_tail {x : ℕ} (large : ¬x<2^61-1) {R : Finset ℕ}
    (mers : ∀ p∈R, ∃ k : ℕ, p+1=2^k) (future : ∀ p∈R, x<p) :
    ∏ p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x : ℚ)-4) := by
  let n := dyadicCeiling x
  have n8 : 8≤n := ceiling_ge large
  have ge (p : ℕ) (hp : p∈R) : n-1≤p := by
    obtain ⟨k,hk⟩ := mers p hp
    have lt : x+1<2^k := by have := future p hp; omega
    have kl := (Nat.log2_lt (by omega : x+1≠0)).mpr lt
    have dv : n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have sparse (p : ℕ) (hp : p∈R) (q : ℕ) (hq : q∈R) (lt : p<q) : 2*p+1≤q := by
    obtain ⟨k,hk⟩ := mers p hp
    obtain ⟨l,hl⟩ := mers q hq
    have order : k<l := by
      by_contra! bo
      have := Nat.pow_le_pow_right (by decide : 0<2) bo
      omega
    have pw : 2^(k+1)≤2^l := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at pw
    omega
  have ht := tail_bound R.card R (n-1) rfl (by omega) ge sparse
  rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one] at ht
  convert ht using 1
  ring

theorem mersenne_dynamic (x : ℕ) (R : Finset ℕ) (hp : ∀p∈R,p.Prime)
    (hm : ∀p∈R,∃k : ℕ,p+1=2^k) (hx : ∀p∈R,x<p) :
    ∏p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (mtDynamic x).val := by
  by_cases h : x<2^61-1
  · rw [mtDynamic,if_pos h]
    exact mersenne_large x R hp hm hx
  · rw [mtDynamic,if_neg h]
    change _ ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x-4 : ℕ) : ℚ)
    rw [Nat.cast_sub (by have := ceiling_ge h; omega : 4≤dyadicCeiling x), Nat.cast_ofNat]
    exact dynamic_tail h hm hx

end Core243Large

/- A computational replay of the exponent-eleven census. No external primality oracle is used. -/
namespace OMA.ElevenCensusReplay

structure Node where
  openPrimes : List ℕ
  parts : List ℕ
  denominator : ℕ
  twos : ℕ
  first : ℕ
  deriving Repr

structure Ratio where
  numerator : ℕ
  denominator : ℕ
  deriving Repr

def threshold : ℕ := 2^262

def includePath (v : Ratio) (p : ℕ) : Ratio :=
  ⟨v.numerator*(p+1),v.denominator*(p-1)⟩

def mersennes : List ℕ := [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def mersenneTail (first : ℕ) : Ratio :=
  if first>2305843009213693951 then
    let z := 2^(first.log2+1)
    ⟨z,z-4⟩
  else
    (mersennes.filter (fun p => first≤p)).foldl includePath ⟨2^60,2^60-1⟩

def valuation (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1+valuation p k (n/p) else 0

theorem valuation_correct {p : ℕ} (hp : p.Prime) (fuel n : ℕ) (hn : 0<n)
    (bound : n<p^fuel) : valuation p fuel n = n.factorization p := by
  induction fuel generalizing n with
  | zero => simp at bound; omega
  | succ k ih =>
    by_cases h : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero h
      have pos : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn d) hp.pos
      have smaller : n/p<p^k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using bound)
      have shape : p*(n/p)=n := Nat.mul_div_cancel' d
      have factor : n.factorization p = 1+(n/p).factorization p := by
        conv_lhs => rw [←shape,Nat.factorization_mul hp.ne_zero pos.ne',Finsupp.add_apply]
        simp [hp.factorization]
      rw [valuation,if_pos h,ih _ pos smaller,factor]
    · rw [valuation,if_neg h,Nat.factorization_eq_zero_of_not_dvd (fun d => h (Nat.mod_eq_zero_of_dvd d))]

def ceiling (s : Node) : ℕ :=
  let N := 2^s.twos
  let G := threshold*(2*s.denominator-N)-N
  let A := (2*(s.openPrimes.length+s.parts.length)+4)*2*threshold*s.denominator
  (A+G-1)/G+1

def floor (s : Node) : ℕ :=
  let N := 2^s.twos
  max s.first (N/(2*s.denominator-N)+1)

def excluded (present : Bool) : List ℕ :=
  [5,7,11,17,19,37,43,67,83,257,331,661] ++ (if present then [] else [23,31])

def validShape (parts : List ℕ) (p : ℕ) : Bool :=
  let j := valuation 3 128 (p+1)
  j==0 || parts.contains j

namespace PP77Admissibility
private def w0x15 (i : Nat) : Nat := if i<7 then if i<3 then if i<1 then 0x2057200188322d8c974b5e3011f62b12a40403387840012100023ea060d40a4041000ee8a3228da7042001b5b1d441c0 else if i<2 then 0x90000020acc00e5018e3fb0569d2c6f4081cc0b1983234788007844a549811980748009b5a30f80e4797cc0e008017a8 else 0xed39520aca050103c0a800071db006618b43d40605007007f748047b002891c40375f8400189d803acf9de098703c0b0 else if i<5 then if i<4 then 0x7151c42440b41402457d76087dc00d99f1474e81785805e5c16b85860bc013763b600e05c18c00e5a0021429420a8d40 else 0x178722b4041483639f088080197e0760618018bd2a6e0650a10610d455285804b4f0140a0651002402001832028410c6 else if i<6 then 0xd82422201c1140926c0043001dd2b81a006001400c000038f0c244100c0a020c841062c4c07c0c0061a0e805e4c897b else 0x433c1008402d2b8623c13064b4c7709c74030d603043c43619802503a61304b9c8110081d809300221b0203410786e20 else if i<11 then if i<9 then if i<8 then 0xe001600ae080a05214830298f80013fe3ac101c430000170dc5016016726194c38ac30b84000f3005246ec00303c3040 else 0x260209eb46c864c02180800f76baa00192205f3002219660048005a6016031680e409eac260601c810002a16040300 else if i<10 then 0x1018f1b664709c24056000472050f9807b07408c309aa035c00748bc0803600b28300b9003b62a60842841d018125930 else 0x9100010f87404020c0d80883e08080ac30a0dc08070af11e82f00ec13237a337398ed85e0030004026041c361f17b748 else if i<13 then if i<12 then 0x1b2b09c341620070361d5c005d7185a18600334c08cce0b110020202800082d418a802294030541428370068a0e701eb else 0x240e4fa0ca1008c800110e0a8086687c3d1050859251506086108910007dd5a20e69150082300185d08001c6dee140 else if i<14 then 0x149db0e00ae8005c828308381d36b4c2823098201de07908cc2e810de8f87381c780f7786f88400b87401c8fc0c0bb40 else 0x61bc00a9839803a0045407cf043010e3208000714d1557000404055082030330003804109416841b0b18400376c412c2
private def w15x30 (i : Nat) : Nat := if i<22 then if i<18 then if i<16 then 0x9c2147c3f1c00080780051c0e0060f4c3184040420858e384328d8f86118dc480d0476a2fe5036401ca8b3c0680b0003 else if i<17 then 0x5b8c47038ecd21860502f404e404422266e07fe9c8c3e6435a1ee98cbd960b08302160201c3c3ea0eaa1d47946e85310 else 0x13c018dc880093700080008017810728319d1e017314280403b456802010361025042fb27854b7e0420a0d66c7404818 else if i<20 then if i<19 then 0x35a27c701d90380d8e1e2604601c1db4a8e000003d284170586001700200061702c0e10b6aea0c1960001ca22d84e26 else 0x7b019030e3920780821b516187040348f46d010001b1e9abcb168015a2310b0241821819e8000020140cc9620143c90 else if i<21 then 0x1825c2186a50428fbe0d8706e60277f795c28c81edc0ca0700081043210ca18f4421c010166180838ca10283c3518944 else 0xdf30030111c5828e9e5d8003b57000895040340785602ef990056e60bc01980b3f407c0ac00018024e0037914262f084 else if i<26 then if i<24 then if i<23 then 0xc18efa000605d52f40b581c5084587c01b65088186dc4e2ba42d201871d045c000df2298db6ab0668f15b96a90130 else 0x5b814720a0f4bc3bdf0380b01362160441841c0f00025a109c51758e056a03010a606a2f58a642230029cdcc0763a002 else if i<25 then 0x14e00c00af00407c07c09c0005480080498918c02dc10ae0c0116d68458103eedd4070074d418c2c615bb7c01a1f01c else 0x18f164630fa063a6c0c140128e01f20053d13b13002020251c0102020a48186e0abd8201a51b808223a1dfe82d03a007 else if i<28 then if i<27 then 0x158024c0057da35d00340e13140173047a948040034291810105408ff40314020234bb020c5a9f1050868200648f3780 else 0xa8384c013880340cd4a806443a634df0d7836300a683eb0739100024010d9809c3c0020c3e9802289d81a7ac5000000 else if i<29 then 0x1a0a6af00c495400c00c8147803639029bb4436038444180070af708043bdc2a1043b0c101b8e50c24900077406d8040 else 0xe20dbcbc617505e5c000015e2400c2fb600c0e0ef81b0e997410316293a9ce5000612100d00d20102af2847580001
private def w30x45 (i : Nat) : Nat := if i<37 then if i<33 then if i<31 then 0x412de601002003f38803c02907a7e0017610035158a30a1a21013b0b5d02a07c0040002c0101bfa021000281c6085003 else if i<32 then 0xf8003f8180021c026ebc8db35d71130231402200332402070d8034a0801450e4033d10101d010f418007538404105f42 else 0xc312a5d62aa5687af02be06a00018b1202f96d63034ba816030d813e180025ed20c061c1007581516206120100806e0 else if i<35 then if i<34 then 0x895f385543c0d70008020831c29408050047e8007042043a388140391cdd8000678012446c428a3f3a3e21038683a90 else 0x64f50f89215d01da5cbc180077061a5a46c02f487840a801d0369c29c0205a00a575e862d081045c3e602a3a203dc1 else if i<36 then 0x538108638350f98613810a9473220eb06b805538da000029bb870fc30e00de801801f82bc2104d57075d0351a800e82c else 0x314c5c0005a6c0c4e0051023451d786000bad2f0854d5043803002a616e68a18984a310ff178038dc0400ebb144238 else if i<41 then if i<39 then if i<38 then 0x8323cc14c86f47a06101ec29006004c51eae3612d8180c1e025d8e000d81c401c0281c006280f67002d632f07017d00 else 0xc6b020e5700602d0003f4080af0210005013902398c578041c31414bb90514400576c400178c3062e5400e23f0ab9044 else if i<40 then 0xc005aa18708e4c0f87c01bc5110345000c054231d3600a30e0099c140c07f370044e2402e00fc2d930c00f1020604306 else 0xafd420c10e9a4c9c001b022b1802bbf80385140e1ea18c0600108740663e202d78093003bf01a50905cd0fcba0a08e32 else if i<43 then if i<42 then 0xc8161e070000b3857860c4350cc215a159286a0c001a8c051d61b8f4415c4b30911e8600021395002f237aa8222a7031 else 0x9c740cd651d0f8620c8011d80010030000629e50068c448015282000a40294708d038001f407c07006454114c67040e3 else if i<44 then 0x418b6f08e68010540072fba89a10a60180e0980c130a00018b49421c381061b0c50389c21ec1fa0000aac00ee0015184 else 0x18dc5d3813fed6400007000030602a30216002588d95ac017a17b844ab9e12080406c20062007950d40630dfcf50600
private def w45x61 (i : Nat) : Nat := if i<53 then if i<49 then if i<47 then if i<46 then 0xe188881180c581354003095003ca80178dcb0101871be0058dc008d9e14e07000816b0981dcc00806a7442880b570800 else 0xc230a2ea81a61400da07046d3801a9e2adc8840e02c07e12fc60438c81f4b805101a7588600e001b86a300218341aec6 else if i<48 then 0x9a95900008804519426033456010238c0193ec22685401dd232624fd8c286422137c4de01f934500310fe554e0808418 else 0x768908be71000683831810ca210e35e281e8c60600da10af019d80b808d00c31409b41798201d218bc0702b00965ec03 else if i<51 then if i<50 then 0x138280b41a09225180028ff17ac6a90c07d29976bee001400d0aa0167703033dc8b5501502a052630e57458000148390 else 0xc18074ec1104ca834083fc16400300878003806a306180002a8ab262802e13700088050635ed82000080e161c09bb00a else if i<52 then 0x82122a234dc64ebde784d4240460071000be8108300008001da80e35c5a008034e007a018584404815402d2079c0e00 else 0xe341781a6717426cc051f32e4072883806f6996210018a3e00b418718030000758e0010312403e1afa02542348802004 else if i<57 then if i<55 then if i<54 then 0x67b056186c3604855e400f0a64d88c40e00e82154e3fe0002003d020780dc0e28318f8303bbeb4806481004dda484e8 else 0x2c0380fa0290800004328800a0a2e0ccf3827627c43003d606a02086d10df160269aa180e2b84f908075e302c6b18c3 else if i<56 then 0x420031c40158845124c2d14415040001adc60057f009303a1be2c6c18350dd5200fd0004bc638ebc5ac0003606140026 else 0x608246030130d2008205a0851076780c061ce42a24b46e840b61c108142219700628018d7821c50c4828fc0280db0bd8 else if i<59 then if i<58 then 0x164006cc6401c51ae62ea2a031487431110183e111b7c40044e80a18171806402200158038c30dbd380a360006c0036 else 0xcec5171c7243a4f35f35c0021cda26b80d35010416dee7c0228e10c001e22c100307001200da32620002e1e6938e040d else if i<60 then 0x7120268003089a0e28dbb6c9bc0003141780847807a170c1f70c27b20ae4d900461f8020140ec2181e049c08380e5200 else 0x4b82001b4fd8e3a0d020026d20201b13d1410b004410849d100501bc0218eec0244585801e86f8017680c0000001019d
private def w61x76 (i : Nat) : Nat := if i<68 then if i<64 then if i<62 then 0x80014833060028508644a31484b08cf0e80658103e03a4079d006015c21144735b23600e06dc0832600000008005020 else if i<63 then 0x6008037760c7ba81e8c39a571ff4284b5c05d95a101589455800387880d8544c05ad403c030608117054800fb0387216 else 0x601c1a1c0018c281a89bf0001003028609860860860228130e4a10686e3503200222b1c00e0c71603000c3719b7c100f else if i<66 then if i<65 then 0x498d40030180d07182f80ec24200e40c6b1008206f712784480027ebed8c0939878ae11e8140601c30801430226d7 else 0xf4510794b1c600c2281c0c02108005941010401c38a7002083f0eb9e103ff9b2238392c4a5249a086fc49b773fb4720c else if i<67 then 0x7d9cc2030e000031047027888c03000281853780030c09a21993460448d86007c473d00d537382e020021f2e681b3a20 else 0x24cdd00c5401fa16b81d9c10816589e80a04ebd3fdd87c280002808580003814c14b1c0086802467568a3d42500c843 else if i<72 then if i<70 then if i<69 then 0x2004c008b0340258b8558ebf0001f0f31800ada02983c0a20040050308c61e0388de02101c60f9398098a00f511021a0 else 0x838105806270200477cfe792c843b10840008b154620ba0007436b46c00004dad4c040c300700403068284004e0d338 else if i<71 then 0x6c31809e0032121c60200c0c7f8cc21e909802172d282e4f004c18780b76e02670020b80085c040beb44d02100004fc0 else 0x476a2a7d061e4008010903f01c0614d801b00ae1200000070110e8ed6a01eb5f2ec1290d00555be2053410456003806a else if i<74 then if i<73 then 0x100c4e2092dc1a006380a00606782a300280044b01fcec0cbe1c6e084f882d0381300860105f70f61508021e50c05ba else 0x8b02500100980c2010024a25003085020042b90c00003f038f040ee7560305e1059e5020218386c00028143983508028 else if i<75 then 0x145c08012407b831680400199d422010301f78697e62041ec7cab8320bd012b1a000775801a89500601c81687b1f80ef else 0xe1df4061d031d961641b700541001aaa6ade03002adc0a1acd80760c5602000b4000ec4024212a02d0a8750dc69e30a5
private def w76x91 (i : Nat) : Nat := if i<83 then if i<79 then if i<77 then 0xc0405800cf91d003fc30e42c30b10b2a20406ea079057371a01c431276af04652205a7082db18d800204b7e05ac3c01 else if i<78 then 0xd806827e79e70002e0e886807ffed2850ac217e001183b0b492426b8002e201e00325c046c082907d110452074a20800 else 0x802711807d04fc0a080007b40c800dc000191aca400023c2caf011a000ac1c2c006a00c7115a044bc901880008226606 else if i<81 then if i<80 then 0x61f4403c4024c308e004a38320b043064c500b323007cab040c10401440c171b00303660800a016c19ba25085875009 else 0xc221d81a408fc8521d000f00058189e4a8ce1451d58c502601007063d120407430f00000c20784f85418140421685418 else if i<82 then 0x3420069818434828075401009580cc016340020639c9ba050d00c5e970c8c500b000724ac85018a69c92c85a1271f144 else 0x9786a79d0913683c92298a06004818067b98021007a200001584c328b040e04644e2b14c0966357820281901840159c0 else if i<87 then if i<85 then if i<84 then 0x304806008140000087d99d01a30014c379200ed16c7383800057a5b0600b7cb1d47181c7538e02f005dda00da2604831 else 0x83007ec22ce3838a008400b06029d64c00b0a2051a7586043063a4005045c6104208cc1800dc18201c0414704cb82197 else if i<86 then 0x59c1a06106f5014618e0284100e06809563c5078dcd404620e86c702054830237331380185bfc7081d0160206e7d73 else 0x5c8e0059643f2c1a1f0c0077b6030754016580701a0a662a607a111839c0e360320100040100456821b816b022510540 else if i<89 then if i<88 then 0xad81430050023c038063201816d42f53903f4401e0828032020c400c70980c7080c25000d00208e22034046128002a28 else 0xd9742c6e21804480a801c42786150744bc00184c0a37a001dc1e7e0105002d080007d078924b012dd92ec64ee800c0a else if i<90 then 0x120a004381fc5aa036016100000e289440401420068009c807803487b4800408f9780120141600e85028c014200367c0 else 0x9c0a276f800000e18612fdc00e83b8038c1163ac38b681c4cb8169c004c600609bc6a6808855cd1030c10259d241e035
private def w91x106 (i : Nat) : Nat := if i<98 then if i<94 then if i<92 then 0xde1c0021c0070c393860002094305a834017a00b244214d0ec9106d20125008c600000d41800180c0e0006614ac935c0 else if i<93 then 0x14806d767a4400b64067cc8280118209fa100b811540f130900000107c002980cc1c6b1ef9e7700808128c06201dad48 else 0xe0000281c6e1e026031480180040065001f09a0a130dde152006db0f890808700002215108061a32005696c18e8c4e00 else if i<96 then if i<95 then 0x145a0043fa331c0b6104e407ab8720198c406380aa9978390350411b403c0057871c20e743275f8c0540518183a1cc16 else 0xe1ea3b600188116071102d87639007d800000392008640002320480e00271d86c3e381d0182f3418634742402db80002 else if i<97 then 0xda7838040ca09750f8f85df0918a0740007343020098fc20158bd0bd75126239e81fe1f42251280c602eb5842802b281 else 0x1c4c400000988c00849052d8ccb12280008741054a4051c24000a023462e4060201020d60adcf85e8a00e07e0700e7ef else if i<102 then if i<100 then if i<99 then 0xa10000d03dc0ec8f90c0bc9e0a00012ece39723040485cc706de838000304ca4145004c0104a2aec70630041a6a0d978 else 0x7fe191412a38048220c40001d0d28e8de01117c802d508a37fd00e81a40121a80ff8e0814012c020183582b03002050 else if i<101 then 0x4011471800c0000038542000e00a3430c020f00214e1815fb841c30c7007400762025e00740201ef80297c3978a14152 else 0xc0027cc0f12143c58006aa5836c0098020065500b0040d77b206e100221e802360ee045cd0540111a0f190f4468014a else if i<104 then if i<103 then 0x82018010362acc09e8112020030000e2225ea14bb777fe2501112ea00b7f1e803309409b08c680ab81c80abc3100526d else 0x4400a01035de880c1b59d3ff4101c000201ae10a14932080003dc01ebd48103800b58000a3005a206603390164a91010 else if i<105 then 0xca34f004e9abb01d19828298000e404042381004414020a244150806a0e0c71041c54107062320a21c16000411b9f71 else 0x50e88000150130175120291030801164f0025c18c63e80f904ad94000432c0b21283b083ab461770e0e30638087204
private def w106x122 (i : Nat) : Nat := if i<114 then if i<110 then if i<108 then if i<107 then 0xe2c7520080b19c70c0963428387500001203cc0408622d00285429b04a30800557004a628f30e220842f204f45ff802f else 0x10812cee9f03c00c0492c64077de5f0906d2c2fc18c40ad0e0608600dbc400890605de0f3b0080001a200c8a37b20a1e else if i<109 then 0x9a911c0060731000004210c0822340000f40410040007b22a42c3802941e00154d106b49a389c0a381648126307930c1 else 0x81ae050b8606c181c20d6bc00100d15ec53881e0200a8b47002008dc3627404082f24c2cd8a008885c920348028c8005 else if i<112 then if i<111 then 0xd804050005904387523a34861b3580000140956040148a2d2859de080d6a02e000176c150d1006800f270400c0000415 else 0x160a0e80060b402c98f72444001428ef8140e0800674069c6800c03a33ba01804fa0407d1c6144033480dd8200628843 else if i<113 then 0x1301fc8005bff05c4818805a1c0c10800b80036838628b2f0b019863811e1810d659e3c0b50c0014047903e03d4d025c else 0xf38a0341ca58753084a6a3016fe006e03007f700300e30c3046b8057608489a00c80703a0179a80fa1b0041020180c2d else if i<118 then if i<116 then if i<115 then 0x120b82a322040d049e636006410000082c28d47e0409e258186400137c008c65c8978e1123e14619bc9040446309f115 else 0x743d069478101b69dc608c05b07820e47146e47be0a8901e63d000828f420141cc2224e21d801b08000252201b84c046 else if i<117 then 0x688154843f461b0502a1088e83002d8304251002f00160612ad0400b004040a280250d82ee4000f59050610c67a5018 else 0x4802cec00c01a3ccf3edb80b006172030a382100e76ce0a0b801b2468d36a04230168033119d36b3d5770100c4c3c000 else if i<120 then if i<119 then 0xdb81580ace05e34a0c0130aae24015c34c38e800051c8108d0002abd104801800314410301d14061f12020ae186a100e else 0x474188003c403a6ae8006603017ffe1d024db3a010ec0780ac40189420386130b8690000c059000b0000744140140 else if i<121 then 0xc03000c0e028a83000ca8c331024018ff3e8e0103dc436c4e21033003077c01070a3120060240700a438a02c74e1b1ee else 0x28828420707a5e61aee07d814267fbc6030848a72cc8012a02ffb7913000387000d0dc3d00f7040b2c30281400870c0
private def w122x137 (i : Nat) : Nat := if i<129 then if i<125 then if i<123 then 0xe88a37a1d0060c7000c061ce1160e52a04961504135e44d44808281e70c002809b1721c64a9407cf08d8033068e0085c else if i<124 then 0x10000d7d450c06c0a82c1a3800180200101e8130008a1e1c00103e81d1a30480fe4068ee219dc74bd89dbed0030b03 else 0x4f823b058a000eb0180317c094851d5400f51606a5228780004810400eaa103635a0260019563ef70000005026061247 else if i<127 then if i<126 then 0x105013e0f180ce8010810a03624185008534ab4018286ba803020b92ed13638e01c760dfc005ed02e147107fe1bc4020 else 0xbdcf7f84986607102bf4004e4713a005000148c2ba3a6035c56809180c0172400030628000b68a40569def1c0005a3e else if i<128 then 0x6c30049f4100000445ba80068059a82ab1c3dacc77470a8704070605703021975825017d08731c906f804017a8038c28 else 0x703218063000a030071004384c503218072000400578d100a31a4c000000e07031d8002e037100709083a281c040f0a3 else if i<133 then if i<131 then if i<130 then 0xa032d60da519038fc0480cd29fd0f05ac6a7e82c3a884079000005900a191e76c0605d808189901c0887000fc62a0bc0 else 0x809100a37c13b7640ca504000e01006091f5148201840950169815b88bc201f06801f94709810300303a1c6a0210b296 else if i<132 then 0x418bd6003c38171c26046421c90018dc1be3585f4123015083050220021a192280431a1d61df003e0216db017f0071c3 else 0x2203296871370c1048c230c9e09664684140000080045430e288f16c8143e86051a471c0c1d401041285e1c3a0b460d2 else if i<135 then if i<134 then 0x5c17dc0d068494686a51bc005fa00002a163e258060b601d14e002a001861c4a82180400e1e600a81e050000c70461f1 else 0x304405e961cf5909c426f820051049aa2c14d10c7fd0a801980700c1e10140f78158cf20c40006300b0000c2024082a else if i<136 then 0x828a0010001d81e0850c4a10f2a1e0ef30414c21db001882021142109c38687f9a2c14044868f8213140390400607240 else 0x1d0ed8410d5d4e01efe0fe408210084aec80385c41b1a3901781800010b00850175c3216a100360001c400fcd001f138
private def w137x152 (i : Nat) : Nat := if i<144 then if i<140 then if i<138 then 0x1050034088c5f8014c381978005af1bc0a07011f89836d4b5400da03500b1800a0d80f7bc0e040026e18c72e30e04000 else if i<139 then 0x15d7fcb286421083a0eed807841088470a8561680110ac215f6341f09a08f8147019e04b04051a0308e008019004580 else 0x400001000c0100403238200da000f658080c30998031a4e6f0084000ec61f0c40482000428403832805058a852000c3 else if i<142 then if i<141 then 0x351418843202110cc4e8b206cd18325b0bfb132042429000030e16038540006007000a85410923805a30802d89c807a0 else 0xd801460040156850000030af5d80028c008243600683840a038d40487180038030427cd0010da462cc9040048c5045c2 else if i<143 then 0x14a75d844230a031c702c008180e394ffd6dc061004068d3c05746d00957a89c0201c1c010500080001802062ac20 else 0x4025600284c21e4108c04c08037c00a040000072027c50bad211c81c30c7030e33b028c206202145512100bf00004e00 else if i<148 then if i<146 then if i<145 then 0x881c460031a00101c8003040bc21191304061a1818188800ec0080838f000104c422d4f0610c609001854061a6038 else 0xc385ca006826007c78900af810c0c06431069d86079626405aa02480003e202baa600b400688f43c2005084205414ac6 else if i<147 then 0x1c8dcc0471200c3e800801001340ae0105ad9d0423e840b02aa4c300208002b0204010251eed33e00000e0f2e0c28e70 else 0xc1006068813774000010881803a60a600e0040012801a207183408caa070e910f808609c803858ef2bd003e410e000f6 else if i<150 then if i<149 then 0x34d380e051581806fb08708071a00082e440140020141425780859806c21a07741030d8010749e10b0000f0e028bc42d else 0xd0e0009009c2c88180007084e06ac5a1d70ea90b81140000037007400a50607e1e580438020023b449481c46941601d8 else if i<151 then 0x530e02c981636c8000800e1200501002ba040030482356452031d8605e1d3c5606231d84656e2bfc5187000180002daa else 0x98015d4041b0268a1c00b4f74051ad080bc0b000ee9b49a8c37100120123a00813010825a188030017acb2d0487e1c03
private def w152x167 (i : Nat) : Nat := if i<159 then if i<155 then if i<153 then 0x4071d4a84aa80c05c0c3083f1080e66c02100e8f7fc901de698c00003c00600c00be56c00600001f70813479a51a5e0a else if i<154 then 0x1b8b2920b97ef51057182a3a1ba187abbb40045a0140e75a1a374c3b1531c0e800f3824114e152930e5200af6c01202 else 0xb791c5020a7b40c00003800103a18001c01bfb78321c0e043000d64d0031187000004da8593118a32380038001f78830 else if i<157 then if i<156 then 0x1e60a3078fb1014800a8080d421b0c8b2821c24440126e420c010077c0116f9a125c604383595611afde0e0016012688 else 0x1ce15018601ac1019d1fed600d0030d20144020a1b4360256abe3e43bcf5fa8620f78146a801c52000000000030835e9 else if i<158 then 0x4f0207dc0f40d806640062184071345490e8a2817ef020dd8432500108c21f8028d88e288040282968e33180f0758681 else 0x1a680f0c71831c8e591556171c3c1ea0e1e8eb87016027085e813a9429faaf019a020e1a005007a1783b520103002c02 else if i<163 then if i<161 then if i<160 then 0x8018438630a10142a30198e42a301e8007046fb3a410307c0001cc00d6cc8047a4d0c36208000100e40b810812f842 else 0x80101043b050235bc6c056a0100000e8089819bc0f0dfe0205012d0009039c3c00cc7030a108e8030e061b4c00827245 else if i<162 then 0x38200fdb2b0be63861af4609f2651309c7006a201e28d86000a0428f40080fc5b249c60020c016801c1c3a2d824406 else 0xc01d58381adb429327c3c812c7026004165017133580b00401acd632034015c00000a030d02ce400201800a080056c6 else if i<165 then if i<164 then 0x103bf00cd1900000186006cc1061c0148433d40810db8130f62200f400f0024446010026030918806870e8000e4037c0 else 0xb8000a0800a1fb0440c0900df81c6035487a3060601080801d1181804160060000367401098c24811706884e80027a1 else if i<166 then 0x1900005f9b031180011f609f0c076d0201c022fcd85190100f0024e80800000880400a41087b80f9309f9c5c30604fd8 else 0x68a01d180c0874305c0304020221690016300084040250e15c6f00982d30cc5207b2d142004200d38880002ae80000b0
private def w167x183 (i : Nat) : Nat := if i<175 then if i<171 then if i<169 then if i<168 then 0xf178187c002018f603fc71a17320010101b20066c64186dfa006a006a700040407c0084566b1e5d0815c004fa2420d84 else 0xe082042388b60a85900331b661a8c6c04f1600a1c4100c03402000480000b61e00627e0fb0e1f7dd48c41ce000c9c100 else if i<170 then 0x143a05230cc0fc0e140f09a800414801cb000020430001c101dc04b8014c0216d4a1b00206769052c1c01de0280f216a else 0x62af80b4078d6d8400d0002be00541000100cc100009c468906000e15004e14931001000001e20c02600130601628540 else if i<173 then if i<172 then 0x1440050e0c289050c0200f6d7f6c3f1c3700000802018402080f57a1d1c2ea0e0800c2b1030058a1d030b807fb100004 else 0x940a2ea00e400247b8085098c300031b9c27004607200dd78c1030680ec2100047d40a00e871040280381c1022b80b80 else if i<174 then 0x3a60200c405f053081320a078041d91aaa350c6a065849b0c12429d78000a0605f22843e030bc20560c10d869d9d8216 else 0x80192a1e1c543ff82d461c0af63c4b50e001d8f031c1030b00100382998828c3fc10019b85098a6c805872144000c06 else if i<179 then if i<177 then if i<176 then 0xe851c40e0a58d086cceb1800f27144438d4502b22c0403003e8f021b32380208c0b80d40087c1970302003fed59405d1 else 0x184222c1bda0140716033c1817908040fc38001000200346e79800101b8041202303201a0070c8144647a009c8008ec0 else if i<178 then 0x100800360ec20100910e4407a0087d13856160a04077820280061a63874200017e398fa89c3406007400c06a00003140 else 0xd7583d0000a0040020373a780020f05c002861b8101071c0008e26e0b035081c80ad20880e6a00f809c040de000bac08 else if i<181 then if i<180 then 0x106a001b902316312b820f93b05086bf014023a0a3097c182c0018e400ea145038c5006406580e08602241668161ea93 else 0xc200200092540d4bc005000100018010f98210043003880c10287c08284184c6caf001b010ec0f3b0a37658cc1c7a1c else if i<182 then 0x36342a8590300200040f0ef04804c6f820805a8e0ac1d48500483818e1c70c9a1022b0c4adbfc01210c607e918186605 else 0x12e0a304ea88038028008fc8400142a3d1c400700060062c61e20011500000042ba23400f44e77000002f62404a304ac
private def w183x198 (i : Nat) : Nat := if i<190 then if i<186 then if i<184 then 0x193c60340c8c2700310614003402803d030483000183006218eabe00022c140d0000e00da9105a90c43003ae1008009 else if i<185 then 0xa058300261837eac2b1a5a00a05a001b0638240a0042603002a640fc05aca0584582a42fa30e080282238f7046080166 else 0x20203c283018024e98a400050c6216112000a2e51871880062fe401c04410d89d7758db811a0cdf0845a0306a108c520 else if i<188 then if i<187 then 0x5001b4068dc2608af0ee0c2f08004a5875950a044001d146040b834020206198040a3c38e0cb8680c080503e332060c0 else 0x2861861d2a810016258f2e1ac00b800005a0ca0e02b01633c75f0ca2593b02002bb38009083c1c548dc370022d65d1c0 else if i<189 then 0xa0114077000d035ea480cc01c00f83e880002060862a0b802d8e8a000c403a5aa9bb001b32a3c43e803006b33d92808 else 0xf3b0681c04310dfcadc3620183df801cac0eb15028ec3e243c0606f70007124bc06860a803a8eac07a83c00142002091 else if i<194 then if i<192 then if i<191 then 0x208605f51820a3e028000e0604f1d016742c1a064ec806a8a046d0d13cdb790046c04a03809018e300051119003a8200 else 0xf430010004037150f8845e4f5f819c982080a72004880745000cc1a4320580000f102045ce300619800b940006281ca0 else if i<193 then 0xbbc26028e7a1021f08140800a84070974d011240010061da47982c670015850c53a0c06040ac01681806800087e8e04 else 0xface181080302083784086825709001c2a000f800028798062803a005e0593aa45ed064860403254c40211a885690003 else if i<196 then if i<195 then 0x56c872348d8000079fc4cb01061001feb925432c20c09204c028603600340fe15e00101900c030eb2b3193243000a32 else 0x25a84c827080f40dc832edd08353efc26f8160025a609b01841474020580071c90c06084d6e18d40178413c38808ac4 else if i<197 then 0x802510007100001980142991e08820000109410cc5158104dac18040004008003303e0c5cef60a1b6cf0a196410041ba else 0x87400c38430a0265800051e0c060060300300100c0c0dfa138c40e341b296fc50a1e868ee89d0e08800cf0e0580ec0d
private def w198x214 (i : Nat) : Nat := if i<206 then if i<202 then if i<200 then if i<199 then 0xf80018182028f38001bd20c0980030fc61ad99802201a604400004a10f86269f5c200b4001fac07f037c1feb83823742 else 0x1f0cec2e07b02a01c01603e2008f72c03400c01adf62180a00148113000c3e140f0a090634a275880c225812000082a else if i<201 then 0xa68143a580409d274083860110060636d149413300ae9f40980e24000086d160180940000001c601023e6157706f0380 else 0x63411bb8016800ae3b9050053000176aec80b00000d281851c0cd81346b01e800100418016b157ba60404f92e6c72484 else if i<204 then if i<203 then 0x1d86d0c010197151804182006a81fa6030c1001007c16000038ea8130118404c10c08a0c1507dc1280c30f883088682a else 0x76d8074ea190088670700185e43e301988180a8b45a2d4c0800003e9cf587811c0fddf8003bbb143c028a8501802f0c3 else if i<205 then 0x9a8130db21c6df00000041849c5e00ac3011fd100019e1ed0acc28042f12b60818e38a001d5cc6023003f19038010186 else 0xb83220b90600006140080600620a84c800030000840241800d01002031dc180b88a05d384c24981577322075572f4024 else if i<210 then if i<208 then if i<207 then 0xd10630180a03621180895a02e076301c05c06206c714202000600461e009cd0400005000a11400a800b3e36408107000 else 0x2131007340801a40311bd147615e006936101850c000200c9a1218a0d0e0740605002716da08800000c0438b751411c0 else if i<209 then 0xc00c21106000bbf81403dc30c809c2ea8c4002204613a09221dfd6a82e601a0e00110090f011840e67d6b18618a3c7c2 else 0xa00880aab1589980002ce1e04803020108260006180b57c7180640c0363c207603ab80e0e800500150001e8784d0da04 else if i<212 then if i<211 then 0x8eb0b4e44c031800006d90280c71c7c3e1838020161c0179400486008fd00284200b2c00238004000086108030a4f420 else 0x100ec0a38fc341002a14b8f8dbd0003281270209860c30f80031b370a2c54000002956d20c80050c06ec0387f0021080 else if i<213 then 0x1070840c06f33420298186f5785a054c09450066180c31d8e0001803480380057008347800008f1606e7400c864085d2 else 0xf3816c16b555148b008007de00dd8f22823e1c00118df2004f810882c025641744a8261e0008187e00044c76d10001a0
private def w214x229 (i : Nat) : Nat := if i<221 then if i<217 then if i<215 then 0xd87140c00027ec1019600630c0aa00618a4746403b56f1181f8002428120102100110016bc0185a189008789b83ba843 else if i<216 then 0xe3020e80c30080a310c559e52e00061eac057c9416c0a2b1426ba00ea341dba05d42430e050180063c11811b7012028 else 0x143940631810e48930146cd0018205418874da6d68a064001788c2078b851381fd0d81c014f00660006842c4c0001576 else if i<219 then if i<218 then 0x344c7040cc224048086c110001cd04b876f0800000af61c0c006c30c7e059b84a1180006026108610646045a381c05f7 else 0x88507ab1000460048550080000690202cd4103800e48453e10702eb4006810034420710acd8028f80878420030e30f63 else if i<220 then 0x3c800040d85067183edb12c8260244b0407928740c36005002110e250c7e342801006865808f634103c0a2010151180 else 0x500e681c0585d004c0402166040eac00047001e1405de440181225e0a846030600030e00c2002840002b020205e42803 else if i<225 then if i<223 then if i<222 then 0x6c0d59406e04d40402003b404c3238a060c040e20b035144084144c100420001470307888001c61840880a0a06195022 else 0x8f5198140144199203438f10007832f87704485802428cc5e68c0a01e0004e9c084261af04060e82a130033004018180 else if i<224 then 0x2c041480241411a889261d0c410029016e1ee338186f85056e00638103020080e300e0481ce85f0221bc4523000000 else 0x215e28a30a34df0940006781c001be14438010703f3ccb805596500818001801d6cb8a00a08808518edb071627184049 else if i<227 then if i<226 then 0x85708503c1191641d055b017630005418494e1c0042f3e9ab80140000fe70c2030340087976006078af8230104008c30 else 0x19a22d7eac169c2028c8222102b000c20be0144e007c000003c028a040253c3410d20a29018093d1504895a05c1354a8 else if i<228 then 0xe0240206002628317cb33008b701c491e0421c0603000169a04102630b03410048012140040e806b81b10e88041d8e7d else 0xc18008822ac400160ae0017ec04785018094630005e04c0225098c600407200628400080834e06ec301b9e0b2ba7be35
private def w229x245 (i : Nat) : Nat := if i<237 then if i<233 then if i<231 then if i<230 then 0x98a43790167fd7a403fcc3d60320291e0b0f410c2c1402ba95608e0818092842618800800bf4d1f24c40294285758f0 else 0x3201180818200800604e6584087419c40090100af93b83bb603200409c200996da1c0f58c1a041c86b2003065444c0 else if i<232 then 0x918838e0063b4d8039423028a9050ef42d4113c40448408ae78180c04043c0201ec3f104f4dbc64001829465a222ba80 else 0x481210a97045ec61c015b20503320809d01000063bb8011a0404260800002201847ebc3814303b0402c010660022bb27 else if i<235 then if i<234 then 0xd40c1005662ae078c8183a1a085040038c801000e31400003430be030e12c20700baa046082803205063180580038a10 else 0x440007180a4819b605868d98405c060a3b774c0a166800200014d2e03600078001200e6500000501f0028dc3ee000006 else if i<236 then 0x41d4e8a7d0021983288aaeb0c02000b420380a1010c30040c430995e13c5a201665e8800006026183008684e86d4253b else 0x660c1f7c80451436101681801d8420080892a4000217e1da4c86281880811371047a56d89dd85ff040060e81c0146007 else if i<241 then if i<239 then if i<238 then 0x410e0451801200097a4282f828033e0081e0120826ac21741e800d80140000c1c000003ba70a00218ce51b0632425002 else 0x805800c87d421761d30c0140cf0b8fb80e101726030068000900264051500470801020073402084191b0f81800980c2a else if i<240 then 0x2f9750a90294803e0771486aad34004070535422081e54d8e3d3c161319402cc0b019000a008740200074c00240c1003 else 0x20d01b2b41981722001f00ba40023e8453c0680880d58604430180c1e23d148bc0b004060b412686f085a3d2401c9c93 else if i<243 then if i<242 then 0x800c0b069e0480cd020215b007f63ab41891c201a8c24033c362262f110028cd01981421bc1850f013e4f00180c9718 else 0xe88fe8386e83bfe145e80108c0901000015604797702036c2040800084343e370382130007db0622e9657a5750b50c2 else if i<244 then 0x83a0008d0061a044654406030ed90c6801ed1101a90416042030bfa880030069a04380001805ccb40a8023e80019240e else 0x76cf1061c3005a40204ac0735913ea90006118c61911880466f8e55062
private def w0x245 (i : Nat) : Nat := if i<122 then if i<61 then if i<30 then if i<15 then w0x15 i else w15x30 i else if i<45 then w30x45 i else w45x61 i else if i<91 then if i<76 then w61x76 i else w76x91 i else if i<106 then w91x106 i else w106x122 i else if i<183 then if i<152 then if i<137 then w122x137 i else w137x152 i else if i<167 then w152x167 i else w167x183 i else if i<214 then if i<198 then w183x198 i else w198x214 i else if i<229 then w214x229 i else w229x245 i
private def word (i : Nat) : Nat := w0x245 i
private def cell (i : Nat) : Nat := (word (i/128) >>> (3*(i%128)))%8
def keep (p : Nat) : Bool :=
  (cell (0+((p*778336783)%1000000007)%10437) ^^^ cell (10437+((p*22341340)%1000000009)%10437) ^^^ cell (20874+((p*146625205)%998244353)%10437)) == p%7+1
def wheel : Nat := 5116497880918837022610

def trial (p : Nat) : Bool :=
  let g:=p.gcd wheel
  if g≤1 then false else if g<p then true else Core243Event.trialReject p

theorem trial_sound {p : Nat} (yes : trial p=true) : ¬p.Prime := by
  simp only [trial] at yes
  split at yes
  · cases yes
  · rename_i nontrivial
    split at yes
    · rename_i small
      intro prime
      have eq := (prime.dvd_iff_eq (by omega : p.gcd wheel≠1)).mp (Nat.gcd_dvd_left p wheel)
      omega
    · exact Core243Event.trialReject_sound yes

def extraWheel : Nat := 0xa9a891421dd5a3f39d171178a15bcf6503b82f90b682ba79bef31f5e13c6e28951a3df58eabd19f7c4a7acc59049c59dd6f40032ba3305868341a423e8973c33ea31bc45a1720b274fd568a8f646676f56900dae411cb0369b97f92ac8145b993ce8a07cff629b7a480c063fdffcff94c0f1a201c40f0cea2f679231cc6c0be03a2fa2c1f356b843837d9d89023e517d229a34f37ad23c7a7ab33eb286bc0a3d0ee9af51397f7cbd1

def extended (p : Nat) : Bool :=
  let g:=p.gcd extraWheel
  decide (1<g ∧ g<p)

theorem extended_sound {p : Nat} (yes : extended p=true) : ¬p.Prime := by
  obtain ⟨h1,h2⟩:=of_decide_eq_true yes
  intro prime
  have eq := (prime.dvd_iff_eq (by omega : p.gcd extraWheel≠1)).mp (Nat.gcd_dvd_left p extraWheel)
  omega
end PP77Admissibility

def excludesComposite (p : Nat) : Bool :=
  if PP77Admissibility.trial p then true else
  if PP77Admissibility.extended p then true else
  if PP77Admissibility.keep p then false else
  Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : Nat} (h : excludesComposite p=true) : ¬p.Prime := by
  unfold excludesComposite at h
  split at h
  · exact PP77Admissibility.trial_sound (by assumption)
  · split at h
    · exact PP77Admissibility.extended_sound (by assumption)
    · split at h
      · cases h
      · rcases Bool.or_eq_true_iff.mp h with y|y
        · exact Core243Event.fermatReject_sound y
        · exact Core243Event.fermatReject_sound y

def choices (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

def slotFloor (choices : List ℕ) (first hi child : ℕ) : ℕ :=
  let known := (choices.find? (fun p => (p+1)%child==0)).getD (max (2*child-1) (hi+1))
  min known (2*child*first-1)

def smoothList (choices : List ℕ) (openPrimes : List ℕ) (j : ℕ) : List ℕ :=
  choices.filter (fun p => valuation 3 128 (p+1)==j && !openPrimes.any (fun r => (p+1)%r==0))

def smoothCap (choices : List ℕ) (s : Node) (hi : ℕ) (v : Ratio) (j : ℕ) : Ratio :=
  let needed := s.parts.count j
  if needed==0 then v else
    let used := (smoothList choices s.openPrimes j).take needed
    let far := max (hi+1) (2*3^j-1)
    let after := used.foldl includePath v
    (List.replicate (needed-used.length) far).foldl includePath after

def cap (ps : List ℕ) (s : Node) (first hi : ℕ) : Ratio :=
  let start := mersenneTail first
  let slots := s.openPrimes.foldl (fun v r => includePath v (slotFloor ps first hi r)) start
  [1,2,3,4,5].foldl (smoothCap ps s hi) slots

def after (s : Node) (p : ℕ) : Node :=
  let k := valuation 2 128 (p+1)
  let j := valuation 3 128 (p+1)
  let d := (p+1)/2^k
  ⟨(s.openPrimes.filter (fun r => (p+1)%r != 0)) ++ [p], s.parts.erase j,
    s.denominator/d*p, s.twos+k, p+1⟩

def run (present : Bool) : ℕ → Node → Bool
  | 0, _ => false
  | fuel+1, s =>
    let N := 2^s.twos
    let D := s.denominator
    if 2*D≤N then true else
    if threshold*(2*D-N)≤N then false else
    let hi := ceiling s
    let lo := floor s
    if hi+1 ≥ 2^128 then false else
    if hi<lo then true else
    let ps := choices present s lo hi
    match ps with
    | [] => true
    | first::_ =>
      let v := cap ps s first hi
      if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then true else
      ps.all (fun p => run present fuel (after s p))

def start (present : Bool) (parts : List ℕ) : Node :=
  if present then ⟨[37],parts,2310687,22,4⟩ else ⟨[19,23,31],parts,282007899,29,4⟩

end OMA.ElevenCensusReplay

/- The exact C++ finite search interval for any genuine remaining set.

The horizon and its analytic proof are the census team's geometric forest
bound, based on the path method in PR #42675.
The final theorem specializes it to the integer state invariant and proves
the lower endpoint from the same state equation.
-/

namespace OMA.ElevenPartitionWindow
open ElevenHorizon
open ElevenForest

theorem next_prime_le_horizon (H D N b : ℕ) (O T : Finset ℕ)
    (hd : 0<D) (hH : 0<H) (hn : 0<N) (gap : (H+1)*N < 2*H*D)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b)
    (weight : 2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ N*∏ p∈T, AW p) :
    ∃ p∈T, p ≤ horizon H D N (O.card+b) := by
  classical
  let h := O.card+b
  let C := horizon H D N h
  let G := 2*H*D-(H+1)*N
  have big : 4*G < (C+1)*G := calc
    _ ≤ 4*(2*H*D) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (2*h+4)*(2*H*D) := Nat.mul_le_mul_right _ (by omega)
    _ < (C+1)*G := horizon_mul H D N h gap
  have bound : 4<C+1 := Nat.lt_of_mul_lt_mul_right big
  by_contra! none
  have cap := geometric_far_weight O T C b (by omega) hO hT hdis hchildren hunique hcost none
  apply (not_lt_of_ge weight) (no_solution_beyond H D N h hd hH hn gap _ ?_)
  change _ ≤ (((C:ℚ)+1+1)/((C:ℚ)+1-1))^h * (((C:ℚ)+1)/((C:ℚ)+1-4))
  rw [show (C:ℚ)+1-1 = C by ring,show (C:ℚ)+1+1 = C+2 by ring,
    show (C:ℚ)+1-4 = C-3 by ring]
  exact cap

end OMA.ElevenPartitionWindow

namespace OMA.ElevenPartitionBridge
open Finset

theorem least_in_window {a z b H : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) :
    ∃ p∈S, (∀ q∈S,p≤q) ∧ 2^z/(2*denominator b O-2^z) < p ∧
    p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card + recipients (partition S)) := by
  let D := denominator b O
  let N := 2^z
  have hd : 0<D := by
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun q hq => (state.old q hq).1.pos)
  have hn : 0<N := by dsimp [N]; positivity
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*N*(∏ q∈S,(q+1)) = 2*2^a*D*(∏ q∈S,q) := by
    simpa only [nexp] using state.balance
  obtain ⟨lo,hi⟩ := ElevenCensusState.from_integer_balance H (2^a) N D S Hle hd
    (fun q hq => (state.future q hq).1.pos) E
  have same : ∏ q∈S,ElevenCensusState.W q = ∏ q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  have costs := recipient_count S (bounded_cost (state.total.le.trans small))
  have gr := graph state
  rw [same] at lo
  obtain ⟨q,hq,qhi⟩ := OMA.ElevenPartitionWindow.next_prime_le_horizon H D N (recipients (partition S)) O S
    hd Hpos hn gap state.old state.future state.disjoint gr.1 gr.2.1 costs.symm.le lo
  have nonempty : S.Nonempty := ⟨q,hq⟩
  let p := S.min' nonempty
  have hp : p∈S := S.min'_mem nonempty
  have lq : ∀r∈S,p≤r := fun _ hr => S.min'_le _ hr
  refine ⟨p,hp,lq,?_,(lq q hq).trans qhi⟩
  have wp (r : ℕ) (hr : r∈S) : 1≤ElevenCensusState.W r := by
    have rp : (0:ℚ)<r := by exact_mod_cast (state.future r hr).1.pos
    unfold ElevenCensusState.W
    apply (le_div_iff₀ rp).mpr
    linarith
  have tail : 1 ≤ ∏r∈S.erase p,ElevenCensusState.W r :=
    Finset.one_le_prod fun r hr => wp r (mem_of_mem_erase hr)
  have N0 : 0≤(N:ℚ) := by positivity
  have weight : (N:ℚ)*ElevenCensusState.W p < 2*D := by
    rw [← Finset.mul_prod_erase S ElevenCensusState.W hp,←mul_assoc] at hi
    exact (le_mul_of_one_le_right (mul_nonneg N0 (by linarith [wp p hp])) tail).trans_lt hi
  have pp : (0:ℚ)<p := by exact_mod_cast (state.future p hp).1.pos
  unfold ElevenCensusState.W at weight
  rw [←mul_div_assoc] at weight
  have bound := (div_lt_iff₀ pp).mp weight
  apply ElevenCensusState.lower_prime
  exact_mod_cast bound

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def fixedPresent : Finset ℕ := {5,7,11,17,19,37,43,67,83,257,331,661}
def fixedAbsent : Finset ℕ := insert 23 (insert 31 fixedPresent)

theorem present_exclusions {T : Finset ℕ} (h : InitialPrime T) :
    Disjoint fixedPresent (T.erase 37) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have hx := (h p (mem_of_mem_erase hs)).2.2
  have n37 := (mem_erase.mp hs).1
  simp only [fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

theorem absent_exclusions {T : Finset ℕ} (h : InitialPrime T) (no37 : 37∉T) :
    Disjoint fixedAbsent ((T.erase 23).erase 31) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have ht := mem_of_mem_erase (mem_of_mem_erase hs)
  have hx := (h p ht).2.2
  have n31 := (mem_erase.mp hs).1
  have n23 := (mem_erase.mp (mem_of_mem_erase hs)).1
  have n37 : p≠37 := fun e => no37 (e ▸ ht)
  simp only [fixedAbsent,fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

/-- Every genuine state with positive gap has a genuine next choice. It passes the
interval, fixed-prime, exact partition, factorization, and exact-division tests.
The final conjunct preserves the lower endpoint for the recursive call. -/
theorem next_choice {a z b H first : ℕ} {O S fixed : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5) (gap : (H+1)*2^z < 2*H*denominator b O)
    (floor : ∀p∈S, first≤p) (exc : Disjoint fixed S) :
    ∃ p∈S, p.Prime ∧ p∉fixed ∧
      max first (2^z/(2*denominator b O-2^z)+1) ≤ p ∧
      p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)) ∧
      0<(p+1).factorization 2 ∧ used p ⊆ O ∧
      p+1=2^(p+1).factorization 2 * oddPart p ∧ cost p≤5 ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      (∀ j, count (S.erase p) j = count S j - if cost p=j then 1 else 0) ∧
      oddPart p∣denominator b O ∧
      (denominator b O/oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,least,lo,hi⟩ := least_in_window state Hpos Hle small gap
  obtain ⟨two,sub,shape,div,den,next⟩ := advance state hp least
  refine ⟨p,hp,(state.future p hp).1,fun hh => Finset.disjoint_left.mp exc hh hp,
    max_le (floor p hp) (by omega),hi,two,sub,shape,bounded_cost (state.total.le.trans small) p hp,
    Or.inr (count_pos hp),erase_count hp,div,den,next,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp exc hf (mem_of_mem_erase hs)
  · intro q hq
    obtain ⟨ne,hqs⟩ := mem_erase.mp hq
    have := least q hqs
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- The finite supplier list contains the least genuine remaining prime.
The list may use any duplicate-free enumeration of the open set. -/
theorem mem_candidates {a z b p lo hi K : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (hp : p∈S) (least : ∀q∈S,p≤q)
    (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (low : lo≤p) (high : p≤hi) (hk : hi+1≤2^K) :
    p∈Core243Event.candidates K b (lo-1) hi opens := by
  obtain ⟨two,sub,shape,_,_,_⟩ := advance state hp least
  let choose := fun c => decide (c∈used p)
  have selected : (opens.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
    exact List.mem_toFinset.mp (rep ▸ sub hc)
  have prodEq : (opens.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  have p5 := (state.future p hp).2
  have max2 : (p+1).factorization 2≤K :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans hk)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  have positive (c : ℕ) (hc : c∈opens) : 0<c := by
    have ho : c∈O := rep ▸ List.mem_toFinset.mpr hc
    exact (state.old c ho).1.pos
  apply Core243Event.candidate_of_form choose positive two max2 max3 (by omega) high
  simpa only [oddPart,mul_assoc,prodEq] using shape

/-- Interface for a finite certificate at the C++ floor and horizon. A
genuine successor survives fixed-prime exclusions, has a valid updated state,
and gives the lower endpoint for the next recursive call. -/
theorem next_listed {a z b H first K lo hi : ℕ} {O S fixed : Finset ℕ}
    (state : State a z b O S) (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) (floor : ∀p∈S,first≤p)
    (exc : Disjoint fixed S) (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (lower : lo=max first (2^z/(2*denominator b O-2^z)+1))
    (upper : hi=ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)))
    (hk : hi+1≤2^K) :
    ∃ p ∈ Core243Event.candidates K b (lo-1) hi opens, p∈S ∧ p.Prime ∧ p∉fixed ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,pr,allowed,loP,hiP,_,_,_,_,slot,_,_,_,step,still,ordered⟩ :=
    next_choice state Hpos Hle small gap floor exc
  have least (q : ℕ) (hq : q∈S) : p≤q := by
    by_cases e : q=p
    · omega
    · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
      omega
  refine ⟨p,mem_candidates state hp least opens nd rep (lower ▸ loP) (upper ▸ hiP) hk,
    hp,pr,allowed,slot,step,still,ordered⟩

end OMA.ElevenPartitionBridge

/- Per-node soundness of the numerical remaining-weight test in the two exponent-eleven
censuses. Candidate records retain the successor's exact power of three and spent ordinary
primes. The primality filter may admit composites. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

structure Entry where
  p : ℕ
  j : ℕ
  spent : Finset ℕ
deriving DecidableEq

def entry (p : ℕ) : Entry := ⟨p,cost p,used p⟩
def ordered (es : List Entry) := es.Pairwise fun e f => e.p ≤ f.p

/-- Sorting and interval facts plus completeness only for future primes with no future child. -/
structure Catalog (O S : Finset ℕ) (es : List Entry) (C : ℕ) : Prop where
  order : ordered es
  bounds : ∀ e∈es, 2≤e.p ∧ e.p≤C
  cover : ∀ p∈S, p≤C → used p ⊆ O → entry p ∈ es

def supplier (es : List Entry) (r m C : ℕ) :=
  let default := max (2*r-1) (C+1)
  let found := ((es.find? (fun e => decide (r∈e.spent))).map Entry.p).getD default
  min (2*r*m-1) (min default found)

def smoothList (es : List Entry) (j : ℕ) :=
  (es.filter fun e => decide (e.spent=∅ ∧ e.j=j)).map Entry.p

def smoothFloor (C j : ℕ) := max (C+1) (2*3^j-1)

def remainingWeight (es : List Entry) (O : Finset ℕ) (n : ℕ → ℕ) (m C : ℕ) : ℚ :=
  (∏r∈O, BW (supplier es r m C)) *
    ((∏j∈Icc 1 5, rootCap (smoothFloor C j) (n j) (smoothList es j)) *
      (Core243Large.mtDynamic (m-1)).val)

private theorem first_match {es : List Entry} {pred : Entry → Bool} (ord : ordered es)
    {e : Entry} (mem : e∈es) (yes : pred e = true) :
    ∃ f, es.find? pred = some f ∧ f.p≤e.p := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases hit : pred a = true
    · refine ⟨a,by simp [List.find?,hit],?_⟩
      rcases List.mem_cons.mp mem with rfl|h
      · exact le_rfl
      · exact head _ h
    · have af : pred a = false := Bool.eq_false_iff.mpr hit
      have m : e∈es := (List.mem_cons.mp mem).resolve_left (fun he => hit (he ▸ yes))
      obtain ⟨f,hf,bound⟩ := ih tail m
      exact ⟨f,by simpa [List.find?,af] using hf,bound⟩

theorem supplier_two {O S : Finset ℕ} {es : List Entry} {C r m : ℕ}
    (cat : Catalog O S es C) (hr : 5 ≤ r) (hm : 2 ≤ m) : 2 ≤ supplier es r m C := by
  have mul : 2*r*2≤2*r*m := Nat.mul_le_mul_left _ hm
  have d : 2 ≤ max (2*r-1) (C+1) := (show 2≤2*r-1 by omega).trans (le_max_left _ _)
  unfold supplier
  apply le_min (by omega)
  apply le_min d
  cases he : es.find? (fun e => decide (r∈e.spent)) with
  | none => exact d
  | some e => exact (cat.bounds _ (List.mem_of_find?_eq_some he)).1

private theorem supplier_le {a z b : ℕ} {O S : Finset ℕ} {es : List Entry} {C m : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (low : ∀ q∈S,m≤q)
    {r p : ℕ} (hr : r∈O) (hp : p∈S) (dv : r∣p+1) : supplier es r m C ≤ p := by
  obtain ⟨rpr,r5⟩ := st.old _ hr
  obtain ⟨ppr,p5⟩ := st.future _ hp
  have step := two_mul_le rpr (by omega) ppr (by omega) dv
  unfold supplier
  by_cases hi : p≤C
  · by_cases old : used p⊆O
    · have yes : (decide (r∈(entry p).spent)) = true :=
        decide_eq_true (used_iff.mpr ⟨rpr,by omega,by omega,dv⟩)
      obtain ⟨f,hf,le⟩ := first_match (pred:=fun e => decide (r∈e.spent)) cat.order
        (cat.cover _ hp hi old) yes
      rw [hf]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans le)
    · obtain ⟨c,hc,hn⟩ := Finset.not_subset.mp old
      obtain ⟨pr,c2,c3,dc⟩ := used_iff.mp hc
      have cS := (mem_union.mp ((graph st).1 _ hp _ pr c2 c3 dc)).resolve_left hn
      have rc : r≠c := fun e => hn (e ▸ hr)
      have tr := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
      have tc := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
      have rc' := (Nat.coprime_primes rpr pr).mpr rc
      have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have both : 2*r*c ∣ p+1 := (Nat.coprime_mul_iff_left.mpr ⟨tc,rc'⟩).mul_dvd_of_dvd_of_dvd
        (tr.mul_dvd_of_dvd_of_dvd even dv) dc
      have size := (Nat.mul_le_mul_left (2*r) (low _ cS)).trans (Nat.le_of_dvd (by omega) both)
      exact (min_le_left _ _).trans (by omega)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (max_le (by omega) (by omega)))

private theorem smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

/-- The smallest retained entry is a lower bound for every future prime: the actual
least prime has only old children and the global horizon places it in the catalog. -/
theorem first_lower {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (within : ∃p∈S,p≤C) :
    ∀q∈S,e.p≤q := by
  obtain ⟨p,hp,hi⟩ := within
  let u := S.min' ⟨p,hp⟩
  have hu : u∈S := S.min'_mem _
  have least (q) (hq : q∈S) : u≤q := S.min'_le _ hq
  obtain ⟨pr,p5⟩ := st.future _ hu
  have listed := cat.cover _ hu ((least _ hp).trans hi) (least_consumes_open hu least pr p5 (graph st).1)
  have eu : e.p≤u := by
    rcases List.mem_cons.mp listed with eq|mem
    · exact le_of_eq (congrArg Entry.p eq.symm)
    · exact (List.pairwise_cons.mp cat.order).1 _ mem
  exact fun q hq => eu.trans (least _ hq)

/-- The exact three factors in the C++ per-node comparison, with the real multiplicities,
including missing recipients and suppliers beyond the horizon. -/
theorem remainingWeight_sound {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (small : ∀q∈S,cost q≤5)
    (within : ∃p∈S,p≤C) :
    (∏p∈S, AW p) ≤ remainingWeight (e::es) O (count S) e.p C := by
  classical
  have low := first_lower st cat within
  have bounds := cat.bounds e (by simp)
  have g := graph st
  apply weight_by_roots O S _ _ _ st.old st.future st.disjoint g.1 g.2.1
  · intro r hr
    exact supplier_two cat (st.old _ hr).2 bounds.1
  · intro r hr p hp hv
    exact supplier_le st cat low hr hp hv
  · intro R sub h
    exact smooth_bound st cat (by omega) small sub h
  · intro R sub h
    apply Core243Large.mersenne_dynamic (e.p-1) R (fun p hp => (st.future _ (sub hp)).1) h
    intro p hp
    have := low p (sub hp)
    omega

end OMA.ElevenRemainingWeight

/- Equality of the executable per-node rational weight and the graph bound. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge
open ElevenCensusReplay
abbrev E := ElevenRemainingWeight.Entry
abbrev Cata := ElevenRemainingWeight.Catalog

def tag (s : Node) (p : ℕ) : E :=
  ⟨p,valuation 3 128 (p+1),(s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset⟩

def val (v : Ratio) : ℚ := (v.numerator:ℚ)/v.denominator
def frac (v : Ratio) : Core243Large.Frac := ⟨v.numerator,v.denominator⟩

private theorem inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem slot_tags (xs : List ℕ) (s : Node) {r first hi : ℕ}
    (hr : r∈s.openPrimes) (bounded : ∀p∈xs,p≤hi) :
    ElevenRemainingWeight.supplier (xs.map (tag s)) r first hi = slotFloor xs first hi r := by
  unfold ElevenRemainingWeight.supplier slotFloor
  rw [List.find?_map]
  have same : (fun e : E => decide (r∈e.spent)) ∘ tag s =
      (fun p => (p+1)%r==0) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [tag,hr]
  rw [same]
  cases h : xs.find? (fun p => (p+1)%r==0) with
  | none => simp [min_comm]
  | some p =>
    have b := bounded _ (List.mem_of_find?_eq_some h)
    have le : p ≤ max (2*r-1) (hi+1) := b.trans ((Nat.le_succ _).trans (le_max_right _ _))
    simp [tag,min_eq_right le,min_comm]

private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact inc_val a (eq ▸ fl))]
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

private theorem cap_value {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j) :
    val (cap (h::t) s h C)=ElevenRemainingWeight.remainingWeight
      ((h::t).map (tag s)) O (count S) h C := by
  let xs := h::t
  let rs := xs.map (tag s)
  have bounds (p : ℕ) (hp : p∈xs) : 2≤p ∧ p≤C :=
    cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds h (by simp [xs])
  have floors (r : ℕ) (hr : r∈s.openPrimes) :
      2 ≤ ElevenRemainingWeight.supplier rs r h C := by
    have ho : r∈O := rep ▸ List.mem_toFinset.mpr hr
    exact ElevenRemainingWeight.supplier_two cat (st.old _ ho).2 hh.1
  let slot := fun r => ElevenRemainingWeight.supplier rs r h C
  let smooth := fun j => rootCap (ElevenRemainingWeight.smoothFloor C j) (count S j)
      (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List ℕ).toFinset = Icc 1 5 := by decide
  have proveJ (j : ℕ) (hj : j∈([1,2,3,4,5]:List ℕ)) (v : Ratio) :
      val (smoothCap xs s C v j) = val v * smooth j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value xs s C j v (fun p hp => (bounds _ hp).1) (by omega)]
    simp only [smooth,rs,smooth_tags,parts j jmem]
  have jint := List.prod_toFinset smooth (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have sint := List.prod_toFinset (fun r => BW (slot r)) nd
  rw [rep] at sint
  unfold cap
  rw [fold_factor _ (smoothCap xs s C) smooth (fun v j hj => proveJ _ hj v),←jint]
  rw [fold_factor _ _ (fun r => BW (slot r)) (by
    intro v r hr
    rw [←slot_tags xs s hr (fun p hp => (bounds _ hp).2)]
    exact inc_val _ ((by decide : 1≤2).trans (floors _ hr))),←sint]
  have mt := congrArg Core243Large.Frac.val (tail_frac h ((by decide : 1≤2).trans hh.1))
  change val (mersenneTail h)=_ at mt
  rw [mt]
  unfold ElevenRemainingWeight.remainingWeight
  change _ = (∏r∈O,BW (slot r))*((∏j∈Icc 1 5,smooth j)*_)
  ring

theorem cap_sound {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (small : ∀p∈S,cost p≤5) (within : ∃p∈S,p≤C) :
    (∏p∈S,AW p) ≤ val (cap (h::t) s h C) := by
  rw [cap_value st cat nd rep parts]
  exact ElevenRemainingWeight.remainingWeight_sound st cat small within

end OMA.ElevenReplayCap

/- Soundness of the sorted candidate catalog at every admissible search node. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay

private theorem old_shape {a z b : ℕ} {s : Node} {S : Finset ℕ}
    {p lo hi : ℕ} (st : State a z b s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (hp : p∈S) (old : used p ⊆ s.openPrimes.toFinset)
    (lp : lo≤p) (high : p≤hi) (limit : hi+1<2^128) :
    p∈Core243Event.candidates 128 b (lo-1) hi s.openPrimes := by
  let choose := fun c => decide (c∈used p)
  have selected : (s.openPrimes.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (old hc),hc⟩⟩
  have prodEq : (s.openPrimes.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := st.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans st.total.le
  apply Core243Event.candidate_of_form choose (fun c hc => (st.old c (List.mem_toFinset.mpr hc)).1.pos)
    twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph st).2.2 p hp)

private theorem true_tag {a z b : ℕ} {s : Node} {S : Finset ℕ} {p : ℕ}
    (st : State a z b s.openPrimes.toFinset S) (limit : p+1<2^128)
    (old : used p ⊆ s.openPrimes.toFinset) : tag s p = ElevenRemainingWeight.entry p := by
  have k : valuation 3 128 (p+1) = cost p :=
    valuation_correct Nat.prime_three _ _ (by omega) (limit.trans_le (Nat.pow_le_pow_left (by decide) 128))
  have spent : (s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨ho,d⟩
      obtain ⟨pr,c5⟩ := st.old c (List.mem_toFinset.mpr ho)
      exact used_iff.mpr ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero d⟩
    · intro hc
      exact ⟨List.mem_toFinset.mp (old hc),Nat.mod_eq_zero_of_dvd (used_iff.mp hc).2.2.2⟩
  simp [tag,ElevenRemainingWeight.entry,k,spent]

theorem choices_catalog {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    (st : State a z s.parts.sum s.openPrimes.toFinset S) (nd : s.openPrimes.Nodup)
    (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p) (limit : hi+1<2^128)
    (survives : ∀p∈S, p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) :
    Cata s.openPrimes.toFinset S ((choices present s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choices,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2≤p ∧ p≤hi
    omega
  · intro p hp hhi old
    have short : p+1<2^128 := by omega
    rw [←true_tag st short old]
    exact List.mem_map_of_mem (survives p hp (old_shape st nd hp old (lower _ hp) hhi limit) short)

theorem choices_cap_cross {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    {h : ℕ} {t : List ℕ} (st : State a z s.parts.sum s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p)
    (limit : hi+1<2^128) (within : ∃p∈S,p≤hi) (small : ∀p∈S,cost p≤5)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (survives : ∀p∈S,p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) (head : choices present s lo hi=h::t) :
    let v := cap (h::t) s h hi
    (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator := by
  let v := cap (h::t) s h hi
  have cat := choices_catalog st nd lo2 lower limit survives
  rw [head] at cat
  have bound := cap_sound st cat nd rfl parts small within
  change (∏p∈S,AW p) ≤ (v.numerator:ℚ)/v.denominator at bound
  change (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator
  by_cases zero : v.denominator=0
  · simp [zero]
  · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
    simpa only [mul_comm] using (le_div_iff₀ pos).mp bound

end OMA.ElevenReplayCap

/- Soundness of the exact integer replay for the exponent-eleven balance. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- Connect the executable node to the actual finite set of unexpanded primes. -/
structure Realizes (present : Bool) (a : ℕ) (s : Node) (S : Finset ℕ) : Prop where
  state : State a s.twos s.parts.sum s.openPrimes.toFinset S
  den : s.denominator = denominator s.parts.sum s.openPrimes.toFinset
  nodup : s.openPrimes.Nodup
  noZero : 0∉s.parts
  counts : ∀ j, 0<j → s.parts.count j = count S j
  small : s.parts.sum≤5
  lower : ∀p∈S,s.first≤p
  fixed : Disjoint (excluded present).toFinset S
  first_two : 2 ≤ s.first

private theorem parts_length (l : List ℕ) (noZero : 0∉l) (small : l.sum≤5) :
    l.length = l.count 1 + l.count 2 + l.count 3 + l.count 4 + l.count 5 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hit : p∈p::l := by simp
    have pos : p≠0 := fun h => noZero (h ▸ hit)
    have le := (List.le_sum_of_mem hit).trans small
    have rest := ih (fun h => noZero (List.mem_cons_of_mem _ h)) (by simpa using
      (show p+l.sum≤5 from small) |> fun h => (by omega : l.sum≤5))
    have cases : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [rest] <;> omega

theorem length_eq {present a s S} (r : Realizes present a s S) :
    s.parts.length = recipients (partition S) := by
  rw [parts_length s.parts r.noZero r.small]
  simp only [recipients,partition]
  rw [r.counts 1 (by decide),r.counts 2 (by decide),r.counts 3 (by decide),r.counts 4 (by decide),
      r.counts 5 (by decide)]

private theorem open_length {xs : List ℕ} (h : xs.Nodup) : xs.toFinset.card = xs.length := by
  rw [List.card_toFinset,List.Nodup.dedup h]

theorem cap_gap {N D : ℕ} (gap : N<threshold*(2*D-N)) :
    (threshold+1)*N<2*threshold*D := by
  have eq : threshold*(2*D-N) = threshold*(2*D)-threshold*N := Nat.mul_sub _ _ _
  rw [eq] at gap
  have same : 2*threshold*D=threshold*(2*D) := by ring
  rw [same, Nat.add_mul, one_mul]
  omega

theorem interval_ceiling {present a s S} (r : Realizes present a s S) :
    ceiling s = ElevenHorizon.horizon threshold (denominator s.parts.sum s.openPrimes.toFinset)
      (2^s.twos) (s.openPrimes.toFinset.card + recipients (partition S)) := by
  have balance : threshold*(2*s.denominator-2^s.twos)-2^s.twos =
      2*threshold*s.denominator-(threshold+1)*2^s.twos := by
    rw [Nat.mul_sub,Nat.add_mul,one_mul]
    have eq : 2*threshold*s.denominator=threshold*(2*s.denominator) := by ring
    omega
  rw [← r.den,open_length r.nodup,←length_eq r]
  simp only [ceiling,ElevenHorizon.horizon,balance]
  ac_rfl

private theorem shape_ok {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (limit : p+1<2^128) : validShape s.parts p=true := by
  have large : p+1<3^128 := limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have v := valuation_correct Nat.prime_three 128 (p+1) (by omega) large
  simp only [validShape,v]
  by_cases e : cost p=0
  · simp [cost] at e
    simp [e]
  · have n := count_pos hp
    have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact n)
    simp [show (p+1).factorization 3 ∈ s.parts from mem]

theorem choice_mem {present a s S p lo hi} (r : Realizes present a s S) (hp : p∈S)
    (raw : p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes)
    (limit : p+1<2^128) : p∈choices present s lo hi := by
  have excludedP : p∉excluded present := fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp
  have composite : excludesComposite p=false := Bool.eq_false_iff.mpr fun bad =>
    excludesComposite_sound bad (r.state.future p hp).1
  have ef : (excluded present).contains p=false := by simpa using excludedP
  simpa only [choices,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
    (show p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes ∧
      ((excluded present).contains p=false ∧ validShape s.parts p=true) ∧ excludesComposite p=false from
      ⟨raw,⟨ef,shape_ok r hp limit⟩,composite⟩)

theorem next_live {present a s S} (r : Realizes present a s S) (ha : 262≤a)
    (_upper : 2^s.twos<2*s.denominator) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) :
    ∃p∈choices present s (floor s) (ceiling s), p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,raw,hp,_,_,_,_,_,ordered⟩ := next_listed r.state (Nat.two_pow_pos _ : 0<threshold) Hle r.small
    (r.den ▸ cap_gap gap) r.lower r.fixed s.openPrimes r.nodup rfl
    (show floor s = _ by simp only [floor,r.den]) (interval_ceiling r) limit.le
  have high : p≤ceiling s := (of_decide_eq_true (List.mem_filter.mp raw).2).2
  have short : p+1<2^128 := by omega
  refine ⟨p,choice_mem r hp raw short,hp,?_,short⟩
  intro q hq
  by_cases e : q=p
  · omega
  · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The only analytic pruning input to the recursive soundness theorem.
The cap ratio is cross-multiplied to allow a zero denominator. -/
def CapSound : Prop :=
  ∀ {present : Bool} {a : ℕ} {s : Node} {S : Finset ℕ} {first : ℕ} {rest : List ℕ},
    Realizes present a s S → 262≤a →
    2^s.twos<2*s.denominator → 2^s.twos<threshold*(2*s.denominator-2^s.twos) →
    ceiling s+1<2^128 → floor s≤ceiling s →
    choices present s (floor s) (ceiling s)=first::rest →
    let v := cap (first::rest) s first (ceiling s)
    (v.denominator:ℚ)*(∏p∈S,ElevenForest.AW p) ≤ v.numerator

private theorem erase_sum {present a s S p} (r : Realizes present a s S) (hp : p∈S) :
    (s.parts.erase (cost p)).sum = s.parts.sum-cost p := by
  by_cases z : cost p=0
  · simp [z,List.erase_of_not_mem r.noZero]
  · have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact count_pos hp)
    have h := (List.perm_cons_erase mem).sum_eq
    simp only [List.sum_cons] at h
    omega

theorem after_realizes {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (least : ∀q∈S,p≤q) (limit : p+1<2^128) :
    Realizes present a (after s p) (S.erase p) := by
  have v2 := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have v3 := valuation_correct Nat.prime_three 128 (p+1) (by omega)
    (limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _))
  obtain ⟨_,_,shape,_,denStep,step⟩ := advance r.state hp least
  have dEq : (p+1)/2^((p+1).factorization 2) = oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  let keep := fun q => (p+1)%q != 0
  have openSet :
      ((s.openPrimes.filter keep) ++ [p]).toFinset = insert p (s.openPrimes.toFinset \ used p) := by
    ext q
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton,
      mem_insert,mem_sdiff,keep,bne_iff_ne]
    by_cases hq : q∈s.openPrimes
    · obtain ⟨pr,q5⟩ := r.state.old q (List.mem_toFinset.mpr hq)
      have eq : q∈used p ↔ (p+1)%q=0 := by
        rw [used_iff]
        exact ⟨fun h => Nat.mod_eq_zero_of_dvd h.2.2.2,
          fun h => ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero h⟩⟩
      simp [hq,eq,or_comm]
    · simp [hq]
  have nextSum : ((after s p).parts).sum = s.parts.sum-cost p := by
    simpa only [after,v3] using erase_sum r hp
  have nextOpens : (after s p).openPrimes.toFinset = insert p (s.openPrimes.toFinset \ used p) := openSet
  have nextTwos : (after s p).twos = s.twos+(p+1).factorization 2 := by simp only [after,v2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [nextTwos,nextSum,nextOpens] using step
  · rw [nextSum,nextOpens]
    simpa only [after,v2,dEq,r.den] using denStep
  · change (s.openPrimes.filter keep ++ [p]).Nodup
    rw [List.nodup_append_comm]
    simp only [List.singleton_append,List.nodup_cons,List.mem_filter,not_and]
    exact ⟨fun hx => (Finset.disjoint_left.mp r.state.disjoint (List.mem_toFinset.mpr hx) hp).elim,
      r.nodup.filter keep⟩
  · exact fun h => r.noZero (List.mem_of_mem_erase h)
  · intro j hj
    simp only [after,v3,List.count_erase,beq_iff_eq,r.counts j hj,erase_count hp]
  · rw [nextSum]
    exact (Nat.sub_le _ _).trans r.small
  · intro q hq
    change p+1≤q
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    have := least q mem
    omega
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp r.fixed hf (mem_of_mem_erase hs)
  · change 2≤p+1
    have := (r.state.future p hp).2
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

theorem weight_bounds {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1) ≤
        (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) ∧
    (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) < 2*s.denominator := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  have Dpos : 0<s.denominator := by
    rw [r.den]
    exact Nat.mul_pos (by positivity) (Finset.prod_pos (fun c hc => (r.state.old c hc).1.pos))
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*2^s.twos*(∏q∈S,(q+1))=2*2^a*s.denominator*(∏q∈S,q) := by
    simpa only [r.den,nexp] using r.state.balance
  have w := ElevenCensusState.from_integer_balance threshold (2^a) (2^s.twos) s.denominator S Hle Dpos
    (fun q hq => (r.state.future q hq).1.pos) E
  have same : ∏q∈S,ElevenCensusState.W q = ∏q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (r.state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  simpa only [same] using w

theorem below_two {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2^s.twos<2*s.denominator := by
  have weight : (1:ℚ)≤∏p∈S,ElevenForest.AW p := by
    apply Finset.one_le_prod
    intro p _
    unfold ElevenForest.AW
    exact le_add_of_nonneg_right (by positivity)
  have h := (le_mul_of_one_le_right (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity) weight).trans_lt
    (weight_bounds r ha).2
  exact_mod_cast h

end OMA.ElevenReplaySound

/-! A faster rational upper bound for each of the four remaining distributions. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
private theorem rapid_smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem rapid_smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := rapid_smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

end OMA.ElevenRemainingWeight
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay
private theorem rapid_inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem rapid_fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem rapid_tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem rapid_smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem rapid_cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem rapid_smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [rapid_fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact rapid_inc_val a (eq ▸ fl))]
    rw [rapid_fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact rapid_inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,rapid_cap_take]

end OMA.ElevenReplayCap

/- Adapted from the 23-and-47 estimate. Each minimal future prime is charged to one ordinary open child. When every
ordinary prime is at least 23 and the ternary budget is spent, only the five
dyadic multipliers below 23 can lead to another future prime. The exact
integer effective floor applies @studer's Graham path bound to this restricted
set of multipliers. The full forest decomposition uses the earlier path
inequality and ordinary-prime uniqueness from the accepted reductions. -/
namespace OMA.ElevenParentRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- If some ternary factors remain, any multiplier smaller than 23 is 3-smooth.
When none remain the multiplier is dyadic. -/
def factors (remaining : Bool) : List Nat :=
  if remaining then [1,2,3,4,6,8,9,12,16,18] else [1,2,4,8,16]
def parentReject (p : Nat) := (excluded true).contains p || excludesComposite p
def multFloor (s : Node) (p : Nat) : Nat :=
  (((factors (!s.parts.isEmpty)).filter (fun k=> !parentReject (2*k*p-1))).foldr min 23)
def shifted (p t : Nat) := 1 + 2*(t*p-1)/(t+1)
def enabled (s : Node) : Bool := 23 ≤ s.first && s.openPrimes.all (fun p=>23 ≤ p)
def effect (s : Node) (p : Nat) : Nat := if enabled s then shifted p (multFloor s p) else p

private theorem factors_ok (remaining : Bool) : ∀ k : Fin 23, k.val=0 ∨ k.val∈factors remaining ∨
    ∃c : Fin 23, 3 ≤ c.val ∧ c.val.Prime ∧ c.val ∣ k.val ∧ (c.val ≠ 3 ∨ remaining=false) := by
  cases remaining <;> decide

private theorem default_lo (xs : List Nat) (pos : ∀x∈xs,1 ≤ x) : 1 ≤ xs.foldr min 23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact le_min (pos _ (by simp)) (ih (fun y h=>pos _ (by simp [h])))
private theorem default_hi (xs : List Nat) : xs.foldr min 23  ≤  23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact (min_le_right _ _).trans ih
private theorem item_hi (xs : List Nat) {k} (hk : k∈xs) : xs.foldr min 23  ≤  k := by
  induction xs with
  | nil => simp at hk
  | cons x xs ih =>
    rcases List.mem_cons.mp hk with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)
theorem multi_pos (s : Node) (p : Nat) : 1 ≤ multFloor s p := by
  apply default_lo
  intro x hx
  have h := (List.mem_filter.mp hx).1
  cases he : (!s.parts.isEmpty) <;> simp [factors,he] at h <;> omega

private theorem mult_max (s : Node) (p : Nat) : multFloor s p ≤ 23 := default_hi _
private theorem first_le {s : Node} {p k : Nat} (mem : k∈factors (!s.parts.isEmpty))
    (h : parentReject (2*k*p-1)=false) : multFloor s p ≤ k :=
  item_hi _ (List.mem_filter.mpr ⟨mem, by simp [h]⟩)

private theorem parent_possible {a s S p} (r : Realizes side a s S) (hp : p∈S) :
    parentReject p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases Bool.or_eq_true_iff.mp h with fixed|bad
  · have incl : (excluded true).toFinset ⊆ (excluded side).toFinset := by cases side <;> decide
    exact Finset.disjoint_left.mp r.fixed (incl (List.mem_toFinset.mpr (List.contains_iff_mem.mp fixed))) hp
  · exact excludesComposite_sound bad (r.state.future _ hp).1

theorem edge_mult {a s S r p} (st : Realizes side a s S) (en : enabled s=true)
    (hr : r∈S) (hp : p∈S) (dv : r∣p+1) : 2*multFloor s r*r  ≤  p+1 := by
  simp only [enabled,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true] at en
  obtain ⟨lower,old⟩ := en
  obtain ⟨rpr,r5⟩ := st.state.future _ hr
  obtain ⟨ppr,p5⟩ := st.state.future _ hp
  have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have co := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
  obtain ⟨k,form⟩ := co.mul_dvd_of_dvd_of_dvd even dv
  have kpos : 0  <  k := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at form
  have mult : multFloor s r  ≤  k := by
    by_cases kbig : 23  ≤  k
    · exact (mult_max s r).trans kbig
    rcases factors_ok (!s.parts.isEmpty) ⟨k,by omega⟩ with zer|good|⟨c,lc,prime,dc,ternary⟩
    · exact False.elim (kpos.ne' zer)
    · apply first_le good
      have e : 2*k*r-1=p := by rw [mul_right_comm,←form]; omega
      rw [e]
      exact parent_possible st hp
    · have dp : c.val∣p+1 := form ▸ dvd_trans dc (dvd_mul_left k (2*r))
      have small := c.isLt
      by_cases c3 : c.val=3
      · have none := ternary.resolve_left (fun h => h c3)
        have zero : s.parts=[] := by
          cases e : s.parts with
          | nil => rfl
          | cons x xs => simp [e] at none
        rw [c3] at dp
        have costpos := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dp
        have limit := (Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) hp).trans st.state.total.le
        simp [zero,cost] at limit
        omega
      · have live := (graph st.state).1 p hp _ prime (by omega) c3 dp
        rcases Finset.mem_union.mp live with ho|hs
        · have h := old c.val (List.mem_toFinset.mp ho); omega
        · have h := st.lower _ hs; omega
  rw [form,mul_right_comm 2 r k]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 mult)

theorem shifted_ge {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) : p  ≤  shifted p t := by
  have h : (p-1)*(t+1)  ≤  2*(t*p-1) := by
    have zp : 0  <  t*p := Nat.mul_pos (by omega) (by omega)
    have e1 : p-1+1=p := by omega
    have e2 : t*p-1+1=t*p := by omega
    have h := Nat.mul_le_mul_left (p+1) ht
    nlinarith only [e1,e2,h]
  have hl := (Nat.le_div_iff_mul_le (by omega : 0 < t+1)).2 h
  unfold shifted
  omega

theorem effect_ge (s : Node) {p : Nat} (hp : 2 ≤ p) : p  ≤  effect s p := by
  unfold effect
  split
  · exact shifted_ge hp (multi_pos s _)
  · exact le_rfl

theorem shifted_cap {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) :
    AW p * BW (2*t*p-1)  ≤  BW (shifted p t) := by
  let E := shifted p t
  have e2 : 2 ≤ E := hp.trans (shifted_ge hp ht)
  have tp : 2 ≤ t*p := (Nat.mul_le_mul_right p ht) |> fun h=> by simpa using hp.trans (by simpa using h)
  have hn : (E-1)*(t+1)  ≤  2*(t*p-1) := by
    simpa only [E,shifted,Nat.add_sub_cancel_left] using Nat.div_mul_le_self (2*(t*p-1)) (t+1)
  have hq : ((E:ℚ)-1)*(t+1)  ≤  2*((t:ℚ)*p-1) := by
    have h : (((E-1)*(t+1):ℕ):ℚ)  ≤  ((2*(t*p-1):ℕ):ℚ) := by exact_mod_cast hn
    push_cast [Nat.cast_sub (show 1  ≤  E by omega),Nat.cast_sub (show 1  ≤  t*p by omega)] at h
    exact h
  have pp : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have tq : (1:ℚ) < (t:ℚ)*p := by exact_mod_cast (show 1 < t*p by omega)
  have eq : (1:ℚ) < E := by exact_mod_cast (show 1 < E by omega)
  have height : 1 ≤ 2*t*p := by nlinarith
  change AW p * BW (2*t*p-1)  ≤  BW E
  unfold AW BW
  push_cast [Nat.cast_sub height]
  have rewrite : (1+1/(p:ℚ))*(((2*(t:ℚ)*p-1)+1)/((2*t*p-1)-1)) =
      1+((t:ℚ)+1)/((t:ℚ)*p-1) := by
    have nz : 2*(t:ℚ)*p-1-1≠0 := by linarith
    have h1 : 1+1/(p:ℚ)=((p:ℚ)+1)/p := by field_simp [ne_of_gt pp]
    have h2 : 1+((t:ℚ)+1)/((t:ℚ)*p-1) =
        (((t:ℚ)*p-1)+(t+1))/((t:ℚ)*p-1) := by
      conv_rhs => rw [add_div,div_self (sub_ne_zero.mpr (ne_of_gt tq))]
    rw [h1,h2,div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero (ne_of_gt pp) nz) (sub_ne_zero.mpr (ne_of_gt tq))).mpr
    ring
  rw [rewrite]
  have rhs : ((E:ℚ)+1)/((E:ℚ)-1)=1+2/((E:ℚ)-1) := by field_simp [sub_ne_zero.mpr (ne_of_gt eq)]; ring
  rw [rhs,add_le_add_iff_left]
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)

end OMA.ElevenParentRapid

namespace ElevenMinimalRoots
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def roots (T : Finset ℕ) := T.filter (fun p => ∀ c ∈ T, ¬ c ∣ p+1)
def sockets (O : Finset ℕ) (p : ℕ) := O.filter (fun c => c ∣ p+1)
def W (p : ℕ) : ℚ := 1+1/(p:ℚ)
def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/-- Use a child in T whenever possible. Every starting vertex then has all its
ordinary children in the already open set, independent of the first-prime cutoff. -/
theorem path_roots (T : Finset ℕ) (β : ℕ → ℚ)
    (hp : ∀ r ∈ T, r.Prime ∧ 5≤r)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r∣p+1 → r∣q+1 → p=q)
    (solo : ∀ p ∈ T, W p ≤ β p)
    (step : ∀ r ∈ T, ∀ p ∈ T, r∣p+1 → W r * β p ≤ β r) :
    (∏ p ∈ T, W p) ≤ ∏ p ∈ roots T, β p := by
  classical
  let g : ℕ → ℕ := fun p =>
    if h : ∃ c ∈ T, c∣p+1 then h.choose else 1
  have one : 1 ∉ T := fun h => by have := (hp _ h).2; omega
  have ga (p : ℕ) (hg : g p ∈ T) : g p ∣ p+1 := by
    by_cases h : ∃ c ∈ T, c∣p+1
    · simpa [g,h] using h.choose_spec.2
    · exact (one (by simpa [g,h] using hg)).elim
  have hf : T.filter (fun q => g q ∉ T) = roots T := by
    ext p
    simp only [roots,Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    by_cases h : ∃ c ∈ T, c∣p+1
    · have hg : g p ∈ T := by simpa [g,h] using h.choose_spec.1
      obtain ⟨c,hc,hd⟩ := h
      exact ⟨fun h => (h hg).elim, fun h => (h c hc hd).elim⟩
    · have hg : g p ∉ T := by simpa [g,h] using one
      exact ⟨fun _ c hc hd => h ⟨c,hc,hd⟩,fun _ => hg⟩
  rw [← hf]
  apply path_bound g β T.card T rfl
  · intro p h; have := (hp _ h).2; omega
  · intro p h hg
    have le := two_mul_le (hp _ hg).1 (by have := (hp _ hg).2; omega)
      (hp _ h).1 (by have := (hp _ h).2; omega) (ga p hg)
    have := (hp _ hg).2
    omega
  · intro p hp' q hq hg he
    exact uniq _ hg p hp' q hq (ga p hg) (by rw [he]; exact ga q (he ▸ hg))
  · exact solo
  · intro p h hg; exact step _ hg _ h (ga p hg)

end ElevenMinimalRoots

namespace OMA.ElevenParentRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem apos (p : Nat) : 0 < AW p := by unfold AW; positivity
private theorem bpos {n : Nat} (h : 2 ≤ n) : 0 < BW n :=
  (apos n).trans_le (one_add_le_B h)
private theorem bone {n : Nat} (hn : 2 ≤ n) : 1  ≤  BW n :=
  (le_add_of_nonneg_right (by positivity : 0  ≤  1/(n:ℚ))).trans (one_add_le_B hn)

theorem path_effect {a s S} (r : Realizes side a s S) :
    (∏p∈S,AW p)  ≤  ∏p∈ElevenMinimalRoots.roots S,BW (effect s p) := by
  apply ElevenMinimalRoots.path_roots S (fun p=>BW (effect s p)) r.state.future
  · intro x hx p hp q hq vp vq
    obtain ⟨pr,ge⟩ := r.state.future _ hx
    exact (graph r.state).2.1 p hp q hq x pr (by omega) (by omega) vp vq
  · intro p hp
    have p5 := (r.state.future _ hp).2
    by_cases en : enabled s=true
    · have mp := multi_pos s p
      have step := shifted_cap (p:=p) (by omega) mp
      have h : 2  ≤  2*multFloor s p*p-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right p mp; omega
      change AW p  ≤  _
      rw [effect,if_pos en]
      exact (le_mul_of_one_le_right (apos _).le (bone h)).trans step
    · simpa [effect,en,ElevenMinimalRoots.W,AW,BW] using (one_add_le_B (p:=p) (by omega))
  · intro x hx p hp dvd
    obtain ⟨xp,x5⟩ := r.state.future _ hx
    obtain ⟨pp,p5⟩ := r.state.future _ hp
    have ordinary := two_mul_le xp (by omega) pp (by omega) dvd
    have height := effect_ge s (p:=p) (by omega)
    have small := B_anti (a:=p) (by omega : 2 ≤ p) height
    change AW x * BW (effect s p)  ≤  BW (effect s x)
    apply (mul_le_mul_of_nonneg_left small (apos _).le).trans
    by_cases en : enabled s=true
    · have m := edge_mult r en hx hp dvd
      have t := multi_pos s x
      have h : 2  ≤  2*multFloor s x*x-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right x t; omega
      have hB := B_anti h (show 2*multFloor s x*x-1 ≤ p by omega)
      rw [effect,if_pos en]
      exact (mul_le_mul_of_nonneg_left hB (apos _).le).trans (shifted_cap (by omega) t)
    · rw [effect,if_neg en]
      apply B_step (by omega) ordinary

theorem root_old {a s S} (st : Realizes side a s S) {p} (hp : p∈ElevenMinimalRoots.roots S) :
    used p ⊆ s.openPrimes.toFinset := by
  obtain ⟨mem,leaf⟩ := mem_filter.mp hp
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  exact (mem_union.mp ((graph st.state).1 p mem _ pr c2 c3 dv)).resolve_right fun hh => leaf _ hh dv

end OMA.ElevenParentRapid

/-! Bounds for one edge with a certified lower bound on the height of its parent. -/
namespace PP77DeepHeight
open ElevenForest OMA.ElevenParentRapid
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def liftHeight (p y : Nat) : Nat := 1+2*p*(y-1)/(y+2*p+1)

private theorem quotient_le (p y : Nat) : 2*p*(y-1)/(y+2*p+1) ≤ 2*p := by
  have m : y-1 ≤ y+2*p+1 := by omega
  have le := Nat.div_le_div_right (c:=y+2*p+1) (Nat.mul_le_mul_left (2*p) m)
  simpa [Nat.mul_div_cancel (2*p) (by omega : 0<y+2*p+1)] using le

theorem lift_upper (p y : Nat) : liftHeight p y ≤ 2*p+1 := by
  unfold liftHeight
  have h:=quotient_le p y
  omega

theorem lift_ge {p y : Nat} (hp : 2≤p) (hy : 2*p≤y+1) : p≤liftHeight p y := by
  have py : (p-1)*(y+2*p+1)≤2*p*(y-1) := by
    have pr : p-1+1=p := by omega
    have yr : y-1+1=y := by omega
    have h := Nat.mul_le_mul_left (p+1) hy
    nlinarith only [pr,yr,h]
  have h:=(Nat.le_div_iff_mul_le (by omega : 0<y+2*p+1)).mpr py
  unfold liftHeight
  omega

theorem lift_mono {p y z : Nat} (hy : 1≤y) (yz : y≤z) : liftHeight p y≤liftHeight p z := by
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le yz
  let k:=2*p*(y-1)/(y+2*p+1)
  have h : k*(y+2*p+1) ≤ 2*p*(y-1) := Nat.div_mul_le_self _ _
  have u : k*b ≤ (2*p)*b := Nat.mul_le_mul_right b (quotient_le p y)
  have ds : y+b-1=y-1+b := by omega
  have bound : k*(y+b+2*p+1) ≤ 2*p*(y+b-1) := by
    rw [ds]; nlinarith only [h,u]
  have out:=(Nat.le_div_iff_mul_le (by omega : 0<y+b+2*p+1)).mpr bound
  exact Nat.add_le_add_left out 1

theorem lift_step {p y : Nat} (hp : 2≤p) (hy : 2*p≤y+1) :
    AW p*BW y ≤ BW (liftHeight p y) := by
  let E:=liftHeight p y
  have hE:2≤E := hp.trans (lift_ge hp hy)
  have hN : (E-1)*(y+2*p+1) ≤ 2*p*(y-1) := by
    simpa only [E,liftHeight,Nat.add_sub_cancel_left] using Nat.div_mul_le_self (2*p*(y-1)) (y+2*p+1)
  have hQ : ((E:ℚ)-1)*(y+2*p+1) ≤ 2*p*(y-1) := by
    have hh : (((E-1)*(y+2*p+1):Nat):ℚ) ≤ ((2*p*(y-1):Nat):ℚ) := by exact_mod_cast hN
    push_cast [Nat.cast_sub (show 1≤E by omega),Nat.cast_sub (show 1≤y by omega)] at hh
    exact hh
  have p0 : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
  have q1 : (1:ℚ)<y := by exact_mod_cast (show 1<y by omega)
  have e1 : (1:ℚ)<E := by exact_mod_cast (show 1<E by omega)
  change (1+1/(p:ℚ))*(((y:ℚ)+1)/((y:ℚ)-1)) ≤ ((E:ℚ)+1)/((E:ℚ)-1)
  have ap : (1+1/(p:ℚ))=((p:ℚ)+1)/p := by field_simp
  rw [ap,div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos p0 (by linarith)) (by linarith)).mpr
  nlinarith only [hQ]

theorem lift_solo {p y : Nat} (hp : 2≤p) (hy : 2*p≤y+1) : AW p≤BW (liftHeight p y) := by
  have positive : 0≤AW p := by unfold AW; positivity
  have b : 1≤BW y := (le_add_of_nonneg_right (by positivity : 0≤1/(y:ℚ))).trans (one_add_le_B (by omega))
  exact (le_mul_of_one_le_right positive b).trans (lift_step hp hy)
end PP77DeepHeight

namespace PP77DeepHeight
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound OMA.ElevenParentRapid
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
private theorem deepFactors (remaining : Bool) : ∀ k : Fin 23, k.val=0 ∨ k.val∈factors remaining ∨
    ∃c : Fin 23, 3 ≤ c.val ∧ c.val.Prime ∧ c.val ∣ k.val ∧ (c.val ≠ 3 ∨ remaining=false) := by
  cases remaining <;> decide

private theorem deepAllowed {a s S p} (r : Realizes side a s S) (hp : p∈S) :
    parentReject p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases Bool.or_eq_true_iff.mp h with fixed|bad
  · have incl : (excluded true).toFinset ⊆ (excluded side).toFinset := by cases side <;> decide
    exact Finset.disjoint_left.mp r.fixed (incl (List.mem_toFinset.mpr (List.contains_iff_mem.mp fixed))) hp
  · exact excludesComposite_sound bad (r.state.future _ hp).1


def options (remaining : Bool) (p : Nat) : List Nat :=
  ((factors remaining).map (fun k=>2*k*p-1)).filter (fun q=> !parentReject q)

theorem possible_edge {a s S r p} (st : Realizes side a s S) (en : enabled s=true)
    (hr : r∈S) (hp : p∈S) (dv : r∣p+1) :
    46*r-1≤p ∨ p∈options (!s.parts.isEmpty) r := by
  simp only [enabled,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true] at en
  obtain ⟨lower,old⟩ := en
  obtain ⟨rpr,r5⟩ := st.state.future _ hr
  obtain ⟨ppr,p5⟩ := st.state.future _ hp
  have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have co := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
  obtain ⟨k,form⟩ := co.mul_dvd_of_dvd_of_dvd even dv
  have kpos : 0  <  k := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at form
  have e : 2*k*r-1=p := by rw [mul_right_comm,←form]; omega
  by_cases kbig : 23≤k
  · left
    have h : 2*23*r≤2*k*r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 kbig)
    omega
  rcases deepFactors (!s.parts.isEmpty) ⟨k,by omega⟩ with zer|good|⟨c,lc,prime,dc,ternary⟩
  · exact False.elim (kpos.ne' zer)
  · right
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨k,good,e⟩,by simp [deepAllowed st hp]⟩
  · have dp : c.val∣p+1 := form ▸ dvd_trans dc (dvd_mul_left k (2*r))
    have small := c.isLt
    by_cases c3 : c.val=3
    · have none := ternary.resolve_left (fun h => h c3)
      have zero : s.parts=[] := by
        cases e : s.parts with
        | nil => rfl
        | cons x xs => simp [e] at none
      rw [c3] at dp
      have costpos := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dp
      have limit := (Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) hp).trans st.state.total.le
      simp [zero,cost] at limit
      omega
    · have live := (graph st.state).1 p hp _ prime (by omega) c3 dp
      rcases Finset.mem_union.mp live with ho|hs
      · have h := old c.val (List.mem_toFinset.mp ho); omega
      · have h := st.lower _ hs; omega

def cap (f : Nat → Nat) (z : Nat) : List Nat → Nat
  | [] => z
  | x::xs => min (f x) (cap f z xs)

private theorem cap_le0 (f : Nat→Nat) (z : Nat) (xs : List Nat) : cap f z xs≤z := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (min_le_right _ _).trans ih

private theorem cap_mem (f : Nat→Nat) (z : Nat) {x : Nat} (xs : List Nat) (m : x∈xs) : cap f z xs≤f x := by
  induction xs with
  | nil => simp at m
  | cons y xs ih =>
    rcases List.mem_cons.mp m with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

private theorem cap_ge (f : Nat→Nat) (z h : Nat) (xs : List Nat) (lo : h≤z)
    (hs : ∀x∈xs,h≤f x) : h≤cap f z xs := by
  induction xs with
  | nil => exact lo
  | cons y xs ih =>
    exact le_min (hs y (by simp)) (ih fun x hx=>hs x (by simp [hx]))

private theorem cap_mono (f g : Nat→Nat) (z : Nat) (xs : List Nat)
    (h : ∀x∈xs,f x≤g x) : cap f z xs ≤ cap g z xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact min_le_min (h x (by simp)) (ih fun y hy=>h y (by simp [hy]))

private theorem options_low {r p : Nat} {rem : Bool} (h : p∈options rem r) (hr : 2≤r) : 2*r-1≤p := by
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp (List.mem_filter.mp h).1
  have k1 : 1≤k := by cases rem <;> simp [factors] at hk <;> omega
  have q := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 k1)
  omega

def height (rem : Bool) : Nat → Nat → Nat
  | 0,p => p
  | k+1,p => liftHeight p (cap (height rem k) (46*p-1) (options rem p))

theorem height_ge (rem : Bool) (d : Nat) (p : Nat) (hp : 2≤p) : p≤height rem d p := by
  induction d generalizing p with
  | zero => rfl
  | succ k ih =>
    apply lift_ge hp
    have lo := cap_ge (height rem k) (46*p-1) (2*p-1) (options rem p) (by omega) (fun q hq=>by
      have h := options_low hq hp
      exact h.trans (ih q (by omega)))
    omega

private theorem window_ge (rem : Bool) (d p : Nat) (hp : 2≤p) :
    2*p≤cap (height rem d) (46*p-1) (options rem p)+1 := by
  have lo := cap_ge (height rem d) (46*p-1) (2*p-1) (options rem p) (by omega) (fun q hq=>by
    have z:=options_low hq hp
    exact z.trans (height_ge rem d q (by omega)))
  omega

theorem height_succ (rem : Bool) (d p : Nat) (hp : 2≤p) : height rem d p≤height rem (d+1) p := by
  induction d generalizing p with
  | zero => exact height_ge rem 1 p hp
  | succ k ih =>
    apply lift_mono
    · have low:=window_ge rem k p hp; omega
    · apply cap_mono
      intro q hq;have lo:=options_low hq hp;exact ih q (by omega)

theorem edges {a s S p q} (real : Realizes side a s S) (en : enabled s=true)
    (hp : p∈S) (hq : q∈S) (dv : p∣q+1) (d : Nat) :
    AW p * BW (height (!s.parts.isEmpty) d q) ≤ BW (height (!s.parts.isEmpty) d p) := by
  let rem:=!s.parts.isEmpty
  obtain ⟨pp,p5⟩:=real.state.future _ hp
  obtain ⟨qp,q5⟩:=real.state.future _ hq
  have p2 : 2≤p := by omega
  have q2 : 2≤q := by omega
  cases d with
  | zero =>
    change AW p * BW q ≤ BW p
    have ordering : 2*p≤q+1 := two_mul_le pp (by omega : p≠2) qp (by omega : q≠2) dv
    exact B_step p2 ordering
  | succ k =>
    let y:=cap (height rem k) (46*p-1) (options rem p)
    have wy : 2*p≤y+1 := window_ge rem k p p2
    have bound : y≤height rem (k+1) q := by
      rcases possible_edge real en hp hq dv with far|small
      · exact (cap_le0 _ _ _).trans (far.trans (height_ge _ _ _ q2))
      · exact (cap_mem _ _ _ small).trans (height_succ _ _ _ q2)
    have pos : 0≤AW p := by unfold AW; positivity
    exact (mul_le_mul_of_nonneg_left (B_anti (by omega : 2≤y) bound) pos).trans (lift_step p2 wy)

theorem solo (rem : Bool) (d p : Nat) (hp : 2≤p) : AW p≤BW (height rem d p) := by
  cases d with
  | zero => exact one_add_le_B hp
  | succ k => exact lift_solo hp (window_ge rem k p hp)

end PP77DeepHeight

namespace PP77DeepHeight
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound OMA.ElevenParentRapid
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def effective (d : Nat) (s : Node) (p : Nat) :=
  if enabled s then height (!s.parts.isEmpty) d p else p

theorem effective_ge (d : Nat) (s : Node) {p : Nat} (hp : 2≤p) : p≤effective d s p := by
  unfold effective
  split
  · exact height_ge _ _ _ hp
  · exact le_rfl

theorem forest {a s S} (st : Realizes side a s S) (d : Nat) :
    (∏p∈S,AW p) ≤ ∏p∈ElevenMinimalRoots.roots S,BW (effective d s p) := by
  apply ElevenMinimalRoots.path_roots S (fun p=>BW (effective d s p)) st.state.future
  · intro r hr p hp q hq vp vq
    obtain ⟨pr,ge⟩:=st.state.future _ hr
    exact (graph st.state).2.1 p hp q hq r pr (by omega) (by omega) vp vq
  · intro p hp
    obtain ⟨pr,ge⟩:=st.state.future _ hp
    unfold effective
    split
    · exact solo _ _ _ (by omega)
    · exact one_add_le_B (p:=p) (by omega)
  · intro p hp q hq div
    change AW p * BW (effective d s q) ≤ BW (effective d s p)
    by_cases en : enabled s=true
    · simpa only [effective,en,if_true] using edges st en hp hq div d
    · simp only [effective,en,if_false]
      obtain ⟨pp,p5⟩:=st.state.future _ hp
      obtain ⟨qp,q5⟩:=st.state.future _ hq
      have low : 2*p≤q+1 := two_mul_le pp (by omega : p≠2) qp (by omega : q≠2) div
      exact B_step (by omega) low

end PP77DeepHeight

namespace PP77DeepHeight
open OMA.ElevenParentRapid

private theorem cap_start (f : Nat→Nat) (x z : Nat) (xs : List Nat) :
    cap f (min x z) xs=min x (cap f z xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [cap,ih,min_left_comm]

def scan (eval : Nat→Nat) (p : Nat) : List Nat → Nat → Nat
  | [], z => z
  | t::ts,z =>
    let q:=2*t*p-1
    if z≤q then scan eval p ts z else
    if parentReject q then scan eval p ts z else
    scan eval p ts (min (eval q) z)

private theorem scan_correct (f g : Nat→Nat) (p : Nat) (ts : List Nat) (z : Nat)
    (eq : ∀t∈ts, f (2*t*p-1)=g (2*t*p-1))
    (lo : ∀t∈ts, 2*t*p-1≤g (2*t*p-1)) :
    scan f p ts z = cap g z ((ts.map (fun t=>2*t*p-1)).filter (fun q=> !parentReject q)) := by
  induction ts generalizing z with
  | nil => rfl
  | cons t ts ih =>
    let q:=2*t*p-1
    have e : f q=g q := eq _ (by simp)
    have low : q≤g q := lo _ (by simp)
    have step (a : Nat) := ih a (fun k h=>eq k (by simp [h])) (fun k h=>lo k (by simp [h]))
    cases bad : parentReject q
    · simp only [List.map_cons,List.filter_cons,show parentReject (2*t*p-1)=false from bad,Bool.not_false,if_true,cap]
      change (if z≤q then scan f p ts z else if parentReject q then scan f p ts z else scan f p ts (min (f q) z))=_
      by_cases already : z≤q
      · rw [if_pos already,step,min_eq_right]
        exact (cap_le0 _ _ _).trans (already.trans low)
      · rw [if_neg already,bad]; simp only [Bool.false_eq_true,if_false,e,step,cap_start] <;> rfl
    · simp only [List.map_cons,List.filter_cons,show parentReject (2*t*p-1)=true from bad,Bool.not_true,Bool.false_eq_true,if_false]
      change (if z≤q then scan f p ts z else if parentReject q then scan f p ts z else scan f p ts (min (f q) z))=_
      simp only [bad,if_true,ite_self,step]

def efficient (rem : Bool) : Nat → Nat → Nat
  | 0,p => p
  | k+1,p => liftHeight p (scan (efficient rem k) p (factors rem) (46*p-1))

theorem efficient_eq (rem : Bool) (k p : Nat) (hp : 2≤p) : efficient rem k p=height rem k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold efficient height
    congr 1
    have low (t : Nat) (ht : t∈factors rem) : 2≤2*t*p-1 := by
      have pos : 1≤t := by cases rem <;> simp [factors] at ht <;> omega
      have h:=Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 pos)
      omega
    exact scan_correct (efficient rem k) (height rem k) p _ _
      (fun t h=>ih _ (low t h)) (fun t h=>height_ge _ _ _ (low t h))
end PP77DeepHeight

namespace PP77DeepHeight
open OMA.ElevenParentRapid OMA.ElevenCensusReplay OMA.ElevenReplaySound
open ElevenForest
namespace Memo
inductive Tree where
  | nil
  | branch (p plain ternary : Nat) (left right : Tree)

def lookup (p : Nat) : Tree → Option (Nat×Nat)
  | .nil => none
  | .branch q a b l r => if p<q then lookup p l else if q<p then lookup p r else some (a,b)

def checked : Tree → Bool
  | .nil => true
  | .branch p a b l r =>
    (a==efficient false 3 p && b==efficient true 3 p) && checked l && checked r

theorem branch_ok {p a b l r}
    (v : (a==efficient false 3 p && b==efficient true 3 p)=true)
    (hl : checked l=true) (hr : checked r=true) : checked (.branch p a b l r)=true := by
  simp only [checked,v,hl,hr,Bool.true_and]

theorem found (p : Nat) (t : Tree) (good : checked t=true) {a b} (hit : lookup p t=some (a,b)) :
    a=efficient false 3 p ∧ b=efficient true 3 p := by
  induction t with
  | nil => simp [lookup] at hit
  | branch q u v l r il ir =>
    simp only [checked,Bool.and_eq_true,beq_iff_eq] at good
    unfold lookup at hit
    split at hit
    · exact il good.1.2 hit
    · split at hit
      · exact ir good.2 hit
      · have eq : p=q := by omega
        cases eq; cases hit; exact good.1.1
def table : Tree := (.branch 6291437 12058588 12058588 (.branch 1048447 1377959 1321330 (.branch 393143 753525 753525 (.branch 113647 217824 217824 (.branch 24571 47095 47095 (.branch 127 244 215 (.branch 7 9 9 (.branch 3 6 5 .nil .nil) (.branch 31 39 39 .nil .nil)) (.branch 18047 33885 33885 (.branch 8191 10765 10765 .nil .nil) .nil)) (.branch 56767 108804 96121 (.branch 36857 65524 65524 (.branch 35327 56036 56036 .nil .nil) .nil) (.branch 94207 180564 160501 (.branch 83471 159987 159987 .nil .nil) .nil))) (.branch 253951 333764 331691 (.branch 190207 364564 324057 (.branch 141311 270847 270847 (.branch 131071 251220 251220 .nil .nil) (.branch 144383 209185 206877 .nil .nil)) (.branch 207551 397807 397807 (.branch 196583 369095 369095 .nil .nil) .nil)) (.branch 288383 457435 452612 (.branch 282577 541606 541606 (.branch 262111 344488 340036 .nil .nil) .nil) (.branch 288767 553471 553471 (.branch 288751 553440 553440 .nil .nil) .nil)))) (.branch 730111 1399380 1399380 (.branch 565247 1083391 1083391 (.branch 553471 1060820 1060820 (.branch 524221 1004757 976136 (.branch 445183 853268 853268 .nil .nil) (.branch 524287 689063 660745 .nil .nil)) (.branch 565241 1083379 1083379 (.branch 565183 1083268 1083268 .nil .nil) .nil)) (.branch 577531 759040 748350 (.branch 576703 1105348 922725 (.branch 576671 1105287 1086288 .nil .nil) .nil) (.branch 681931 1307035 1307035 (.branch 589711 650715 650715 .nil .nil) .nil))) (.branch 786431 1507327 1442226 (.branch 761623 1459778 1459778 (.branch 761087 1207242 1159752 (.branch 745231 1422802 1371225 .nil .nil) .nil) (.branch 786271 1507020 1486376 (.branch 770047 1475924 1311932 .nil .nil) .nil)) (.branch 909151 1742540 1742540 (.branch 908287 1740884 1547452 (.branch 830111 1591047 1588518 .nil .nil) .nil) (.branch 1015423 1796518 1796518 (.branch 909247 1742724 1549088 .nil .nil) .nil))))) (.branch 2282207 3620053 3477649 (.branch 1491967 2859604 2441401 (.branch 1173343 2056144 2056144 (.branch 1153531 2210935 2113788 (.branch 1117471 2141820 2141820 (.branch 1048573 2009765 1786458 .nil .nil) (.branch 1153343 2210575 2210575 .nil .nil)) (.branch 1155071 1832182 1781314 (.branch 1155061 2213867 2125313 .nil .nil) .nil)) (.branch 1363727 2613811 2509258 (.branch 1362407 2611281 2611281 (.branch 1179421 1507038 1504643 .nil .nil) .nil) (.branch 1491403 2638636 2540909 (.branch 1363847 2614041 2614041 .nil .nil) .nil))) (.branch 1816543 3481708 3094851 (.branch 1660367 3182371 2737704 (.branch 1572607 3014164 2667669 (.branch 1521983 2414180 2414180 .nil .nil) .nil) (.branch 1695467 2456425 2393600 (.branch 1694207 3247231 3247231 .nil .nil) .nil)) (.branch 2096893 4019045 3572485 (.branch 2031103 3593490 3593490 (.branch 2029567 3890004 3457781 .nil .nil) .nil) (.branch 2260967 4333521 4333521 (.branch 2259967 4331604 3850314 .nil .nil) .nil)))) (.branch 3047423 5840895 5840895 (.branch 2727727 5228144 5228144 (.branch 2610583 4574736 4574736 (.branch 2306671 4421120 4421120 (.branch 2282303 4374415 3888368 .nil .nil) (.branch 2358911 4521247 4340397 .nil .nil)) (.branch 2727407 3951519 3927466 (.branch 2613901 5009977 5009977 .nil .nil) .nil)) (.branch 3043063 5832538 5184478 (.branch 3042943 5832308 5832308 (.branch 2979967 5711604 5711604 .nil .nil) .nil) (.branch 3047411 5840872 5760860 (.branch 3047167 5840404 5840404 .nil .nil) .nil))) (.branch 3518551 4624381 4578355 (.branch 3145721 6029299 5693240 (.branch 3145327 6028544 6028544 (.branch 3079627 5902619 5902619 .nil .nil) .nil) (.branch 3391103 6499615 5672391 (.branch 3389951 6497407 6497407 .nil .nil) .nil)) (.branch 4717631 9042127 9042127 (.branch 4194271 7420634 7254955 (.branch 3519553 6745810 6745810 .nil .nil) .nil) (.branch 6290681 12057139 12057139 (.branch 6152191 10337928 10316338 .nil .nil) .nil)))))) (.branch 2147477503 4115998548 4115998548 (.branch 150964223 289348095 257198306 (.branch 37741567 72338004 72338004 (.branch 18874343 36175825 32101245 (.branch 9437171 18087912 17364395 (.branch 9435263 18084255 18084255 (.branch 9228287 17687551 17687551 .nil .nil) (.branch 9435641 18084979 17715898 .nil .nil)) (.branch 16777183 32156268 28583349 (.branch 12581357 24114268 24114268 .nil .nil) .nil)) (.branch 33554167 64312154 55454791 (.branch 33548287 64300884 64300884 (.branch 25161727 48226644 48226644 .nil .nil) .nil) (.branch 37741471 72337820 70429009 (.branch 37741007 59865046 59865046 .nil .nil) .nil))) (.branch 98435053 188667185 188667185 (.branch 49217527 64685892 64685892 (.branch 49211527 94322094 94322094 (.branch 49209343 94317908 94317908 .nil .nil) .nil) (.branch 73814287 97013063 96047506 (.branch 67108351 118730160 118730160 .nil .nil) .nil)) (.branch 100650623 188976680 188976680 (.branch 100646911 192906580 190264024 (.branch 98554111 129528260 129528260 .nil .nil) .nil) (.branch 150964031 289347727 289347727 (.branch 100663097 192937603 192937603 .nil .nil) .nil)))) (.branch 805300003 1543491673 1543491673 (.branch 402603647 771656991 685917325 (.branch 201326143 385875108 385875108 (.branch 197096191 377767700 377767700 (.branch 196870111 377334380 356302627 .nil .nil) (.branch 201325001 319343105 319343105 .nil .nil)) (.branch 301989503 578813215 578813215 (.branch 301928447 566886064 566886064 .nil .nil) .nil)) (.branch 536866807 1028994714 1028994714 (.branch 402651967 771749604 681791061 (.branch 402650111 771746047 771746047 .nil .nil) .nil) (.branch 805203967 1543307604 1543307604 (.branch 590610431 936830339 936830339 .nil .nil) .nil))) (.branch 1577046271 2015114679 2011912850 (.branch 805304831 1543500927 1543500927 (.branch 805300211 1543492072 1543492072 (.branch 805300007 1543491681 1368297357 .nil .nil) .nil) (.branch 1574961151 3018675540 3016384449 (.branch 1073733343 2057988908 2057988908 .nil .nil) .nil)) (.branch 1610416127 2554453167 2484642025 (.branch 1610407423 3086614228 3086614228 (.branch 1610283007 3086375764 3086375764 .nil .nil) .nil) (.branch 2147205121 4115476482 4115476482 (.branch 1610600063 3086983455 3086983455 .nil .nil) .nil))))) (.branch 51539607551 98784247807 98784247807 (.branch 6442431487 8467195668 8467195668 (.branch 3221200127 6173966911 6173966911 (.branch 3153539071 5579338357 5579338357 (.branch 2362179583 4527510868 4527510868 (.branch 2147483647 4116010324 4116010324 .nil .nil) (.branch 2415916031 4630505727 4590656280 .nil .nil)) (.branch 3220827647 5882206323 5870875711 (.branch 3220676611 4115309003 4115309003 .nil .nil) .nil)) (.branch 6299826583 12074667618 11828245830 (.branch 4294148101 8198425428 8198425428 (.branch 3221219327 5109520312 5109520312 .nil .nil) .nil) (.branch 6441664507 12346523639 10927221468 (.branch 6441271103 12345769615 12176649483 .nil .nil) .nil))) (.branch 12882804607 24692042164 24670626689 (.branch 9663663103 18522020948 18522020948 (.branch 8588877823 16462015828 16462015828 (.branch 6442432511 10219030880 10219030880 .nil .nil) .nil) (.branch 12882796543 24692026708 21948468185 (.branch 12599687167 24149400404 24149400404 .nil .nil) .nil)) (.branch 25769730047 36650282733 36650282733 (.branch 25769730043 49391982583 49391982583 (.branch 12883310591 24693011967 24693011967 .nil .nil) .nil) (.branch 51539200463 98783467555 98783467555 (.branch 25769752831 49199839387 48715423160 .nil .nil) .nil)))) (.branch 206158430111 395136991047 395136991047 (.branch 137437872127 263422588244 227142830581 (.branch 103058112511 182333583674 182333583674 (.branch 100797496831 193195202260 193195202260 (.branch 68718952447 131711325524 131711325524 .nil .nil) (.branch 100931600383 176870614005 176706996415 .nil .nil)) (.branch 137422045183 240815774416 240815774416 (.branch 103078428671 197566988287 197566988287 .nil .nil) .nil)) (.branch 206156853887 395133969951 395133969951 (.branch 206116487167 395056600404 395056600404 (.branch 201595027327 386390469044 386390469044 .nil .nil) .nil) (.branch 206157807103 395135796948 395135796948 (.branch 206156857343 387070017869 387070017869 .nil .nil) .nil))) (.branch 2199006445567 4214762354004 4214762354004 (.branch 412316045311 790272420180 758661523373 (.branch 412249747423 790145349228 790145349228 (.branch 274842779647 526781994324 505710714551 .nil .nil) .nil) (.branch 1099503239167 2107381208404 2107381208404 (.branch 824633720831 1580547964927 1580547964927 .nil .nil) .nil)) (.branch 26388279066623 50577534877695 44957808780173 (.branch 8796067856383 16859130058068 16859130058068 (.branch 3298534881791 6322191856767 6322191856767 .nil .nil) .nil) (.branch 2305843009213693951 4419532434326246740 4358990894129996784 (.branch 70359751589887 134856190547284 134856190547284 .nil .nil) .nil)))))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem correct : checked table=true := by decide +kernel
end Memo

def fast (s : Node) (p : Nat) : Nat :=
  if enabled s then
    if p<2 then effective 3 s p else
    match Memo.lookup p Memo.table with
    | none => efficient (!s.parts.isEmpty) 3 p
    | some (u,v) => if s.parts.isEmpty then u else v
  else p

theorem fast_eq (s : Node) (p : Nat) : fast s p=effective 3 s p := by
  unfold fast
  by_cases e : enabled s=true
  · rw [if_pos e]
    by_cases h : p<2
    · rw [if_pos h]
    · rw [if_neg h]; unfold effective; rw [if_pos e]
      cases z : Memo.lookup p Memo.table with
      | none => exact efficient_eq _ _ _ (by omega)
      | some ab =>
        obtain ⟨u,v⟩:=ab
        obtain ⟨hu,hv⟩:=Memo.found p _ Memo.correct z
        cases empt : s.parts.isEmpty <;> simp [hu,hv,efficient_eq _ _ _ (by omega : 2≤p)]
  · rw [if_neg e]; simp [effective,e]

theorem fast_ge (s : Node) {p : Nat} (hp : 2≤p) : p≤fast s p := by
  rw [fast_eq]; exact effective_ge _ _ hp

theorem fast_forest {a s S} (st : Realizes side a s S) :
    (∏p∈S,AW p) ≤ ∏p∈ElevenMinimalRoots.roots S,BW (fast s p) := by
  simpa only [fast_eq] using forest st 3
end PP77DeepHeight

namespace OMA.ElevenParentRapid
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplayCap ElevenReplaySound
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
set_option maxHeartbeats 1000000 in
theorem owned_forest {a s S} (st : Realizes side a s S) (F : Nat→Nat) (smooth mers : ℚ)
    (hf : ∀r∈s.openPrimes.toFinset, 2 ≤ F r)
    (charge : ∀p∈ElevenMinimalRoots.roots S,(used p).Nonempty →
      ∃r∈used p,F r ≤ PP77DeepHeight.fast s p)
    (hsmooth : ∀R⊆S,(∀p∈R,3∣p+1 ∧ ∃k j:Nat,p+1=2^k*3^j)→(∏p∈R,BW (PP77DeepHeight.fast s p)) ≤ smooth)
    (hmers : ∀R⊆S,(∀p∈R,∃k:Nat,p+1=2^k)→(∏p∈R,BW (PP77DeepHeight.fast s p)) ≤ mers) :
    (∏p∈S,AW p)  ≤  (∏r∈s.openPrimes.toFinset,BW (F r))*(smooth*mers) := by
  classical
  let roots:=ElevenMinimalRoots.roots S
  let A:=roots.filter (fun p=>(used p).Nonempty)
  let E:=roots.filter (fun p=>¬(used p).Nonempty)
  let E3:=E.filter (fun p=>3∣p+1)
  let EM:=E.filter (fun p=>¬3∣p+1)
  let wt:=fun p=>BW (PP77DeepHeight.fast s p)
  have rootmem : ∀p∈roots,p∈S := fun p h=>(Finset.mem_filter.mp h).1
  have eb : ∀p∈E,used p=∅ := fun p h=>Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp h).2
  have esub : E⊆S := fun p h=>rootmem _ (Finset.mem_filter.mp h).1
  have e3sub : E3⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have emsub : EM⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have eform : ∀p∈E,p+1=2^(p+1).factorization 2*3^(cost p) := by
    intro p hp
    simpa [eb p hp] using candidate_shape ((graph st.state).2.2 p (esub hp))
  have bound3 := hsmooth E3 e3sub (by
    intro p hp
    exact ⟨(mem_filter.mp hp).2,_,_,eform p (mem_filter.mp hp).1⟩)
  have boundM := hmers EM emsub (by
    intro p hp
    obtain ⟨he,n⟩:=mem_filter.mp hp
    use (p+1).factorization 2
    have zero : cost p=0 := Nat.factorization_eq_zero_of_not_dvd n
    simpa [zero] using eform p he)
  have effnonneg {p} (h : p∈S) : 0  ≤  wt p := by
    have p5:=(st.state.future _ h).2
    apply (bpos _).le
    exact (show 2 ≤ p by omega).trans (PP77DeepHeight.fast_ge s (by omega))
  have effle {p} (h : p∈S) : wt p ≤ BW p := by
    have p5:=(st.state.future _ h).2
    exact B_anti (by omega : 2 ≤ p) (PP77DeepHeight.fast_ge s (by omega))
  have e_bound : (∏p∈E,wt p)  ≤  smooth*mers := by
    have decomp := (Finset.prod_filter_mul_prod_filter_not E (fun p=>3∣p+1) wt).symm
    change (∏p∈E,wt p)=(∏p∈E3,wt p)*(∏p∈EM,wt p) at decomp
    rw [decomp]
    have le3 := bound3
    have leM := boundM
    exact mul_le_mul le3 leM (Finset.prod_nonneg fun p hp=>effnonneg (emsub hp))
      ((Finset.prod_nonneg fun p hp=>effnonneg (e3sub hp)).trans le3)
  have assign : ∀p∈A,∃r∈used p,F r ≤ PP77DeepHeight.fast s p := fun p h=>
    charge p (mem_filter.mp h).1 (mem_filter.mp h).2
  let g:=fun p=>if h:p∈A then (assign p h).choose else 0
  have info (p) (hp : p∈A) : g p∈used p ∧ F (g p) ≤ PP77DeepHeight.fast s p := by
    simpa [g,hp] using (assign p hp).choose_spec
  have gold (p) (hp : p∈A) : g p∈s.openPrimes.toFinset :=
    root_old st (mem_filter.mp hp).1 (info p hp).1
  have inj : Set.InjOn g (A:Set Nat) := by
    intro p hp q hq same
    obtain ⟨pr,nt,nh,dv⟩ := used_iff.mp (info p hp).1
    have eq2 := (used_iff.mp (info q hq).1).2.2.2
    exact (graph st.state).2.1 p (rootmem _ (mem_filter.mp hp).1) q (rootmem _ (mem_filter.mp hq).1)
      _ pr nt nh dv (same ▸ eq2)
  have hA : (∏p∈A,wt p) ≤ ∏r∈s.openPrimes.toFinset,BW (F r) := by
    calc _  ≤  ∏p∈A,BW (F (g p)) := Finset.prod_le_prod (fun p hp=>effnonneg (rootmem _ (mem_filter.mp hp).1))
           (fun p hp=>B_anti (hf _ (gold p hp)) (info p hp).2)
         _ = ∏r∈A.image g,BW (F r) := (Finset.prod_image (f:=fun r=>BW (F r)) (s:=A) (g:=g) inj).symm
         _  ≤  _ := by
           apply Finset.prod_le_prod_of_subset_of_one_le
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact gold p hp
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact (bpos (hf _ (gold _ hp))).le
           · exact fun z hz _=>bone (hf _ hz)
  have first := PP77DeepHeight.fast_forest st
  change (∏p∈S, AW p)  ≤  ∏p∈roots,wt p at first
  apply first.trans
  rw [←Finset.prod_filter_mul_prod_filter_not roots (fun p=>(used p).Nonempty) wt]
  exact mul_le_mul hA e_bound (Finset.prod_nonneg (fun p hp=>effnonneg (esub hp)))
    (Finset.prod_nonneg (fun p hp=>(bpos (hf _ hp)).le))

end OMA.ElevenParentRapid


/-! The charge is attached to the root prime. Distinct roots can have the same certified path bound. -/
namespace PP77RootHeight
open Finset ElevenForest OMA.ElevenParentRapid
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem one_le_weight {n : Nat} (h : 2≤n) : 1 ≤ ElevenForest.BW n := by
  unfold ElevenForest.BW
  have hn : (1:ℚ)<n := by exact_mod_cast (show 1<n by omega)
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

private theorem one_le_cap {F : Nat} (h : 2 ≤ F) (b : Nat) (xs : List Nat)
    (hs : ∀ n∈xs,2≤n) : 1 ≤ rootCap F b xs := by
  induction b generalizing xs with
  | zero => simp [rootCap]
  | succ k ih =>
    cases xs with
    | nil => exact one_le_pow₀ (one_le_weight h)
    | cons y ys =>
      exact one_le_mul_of_one_le_of_one_le (one_le_weight (hs y (by simp)))
        (ih ys (fun q hq=>hs q (by simp [hq])))

theorem indexed_cap (value price : Nat → Nat) {F : Nat} (hf : 2 ≤ F)
    (b : Nat) (keys : List Nat) (R : Finset Nat)
    (bounds : ∀ p∈keys, 2≤price p ∧ price p≤F ∧ price p≤value p)
    (ordered : keys.Pairwise (fun p q=>price p≤price q)) (card : R.card≤b)
    (cover : ∀ p∈R, p∈keys ∨ F≤value p) :
    (∏p∈R,ElevenForest.BW (value p)) ≤ rootCap F b (keys.map price) := by
  classical
  induction b generalizing keys R with
  | zero =>
    have empty : R=∅ := Finset.card_eq_zero.mp (by omega)
    simp [empty,rootCap]
  | succ b ih =>
    cases keys with
    | nil =>
      apply prod_le_pow_of_card (one_le_weight hf) _ card
      intro p hp
      have low : F≤value p := by simpa using cover p hp
      exact ⟨zero_le_one.trans (one_le_weight (hf.trans low)),B_anti hf low⟩
    | cons y ys =>
      obtain ⟨ord,tail⟩ := List.pairwise_cons.mp ordered
      have hy := bounds y (by simp)
      have inTail : ∀p∈ys,2≤price p ∧ price p≤F ∧ price p≤value p :=
        fun p hp => bounds p (List.mem_cons_of_mem _ hp)
      by_cases nonempty : R.Nonempty
      · obtain ⟨q,hq,pick⟩ : ∃q∈R,y∈R → q=y := by
          by_cases yes : y∈R
          · exact ⟨y,yes,fun _=>rfl⟩
          · obtain ⟨q,hq⟩:=nonempty; exact ⟨q,hq,fun h=>(yes h).elim⟩
        have low : price y≤value q := by
          rcases cover q hq with eq|far
          · rcases List.mem_cons.mp eq with eq|tail
            · exact eq ▸ hy.2.2
            · exact (ord q tail).trans (inTail q tail).2.2
          · exact hy.2.1.trans far
        have rest := ih ys (R.erase q) inTail tail (by rw [Finset.card_erase_of_mem hq]; omega)
          (by
            intro p hp
            obtain ⟨ne,hr⟩:=Finset.mem_erase.mp hp
            rcases cover p hr with found|far
            · rcases List.mem_cons.mp found with eq|mem
              · subst p; exact (ne (pick hr).symm).elim
              · exact Or.inl mem
            · exact Or.inr far)
        rw [←Finset.mul_prod_erase R (fun p=>ElevenForest.BW (value p)) hq]
        apply mul_le_mul (B_anti hy.1 low) rest _ (zero_le_one.trans (one_le_weight hy.1))
        apply Finset.prod_nonneg
        intro p hp
        rcases cover p (Finset.mem_of_mem_erase hp) with mem|far
        · exact zero_le_one.trans (one_le_weight ((bounds p mem).1.trans (bounds p mem).2.2))
        · exact zero_le_one.trans (one_le_weight (hf.trans far))
      · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
        rw [empty,Finset.prod_empty]
        apply one_le_cap hf
        intro p hp
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact (bounds q hq).1
end PP77RootHeight

namespace PP77RootHeight
open Finset ElevenForest OMA.ElevenParentRapid Core243Large
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/- Finite Mersenne classification from the existing Core243Large census. -/
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩

theorem shifted_mersennes (s : OMA.ElevenCensusReplay.Node) (L : Nat) (R : Finset Nat)
    (prime : ∀ p∈R,p.Prime) (shape : ∀ p∈R,∃ k : Nat,p+1=2^k) (least : ∀ p∈R,L≤p) :
    (∏p∈R,ElevenForest.BW (PP77DeepHeight.fast s p)) ≤
      (∏p∈mValues.toFinset.filter (fun p=>L≤p),ElevenForest.BW (PP77DeepHeight.fast s p)) * ((2^60 : ℚ)/(2^60-1)) := by
  classical
  let S := R.filter (fun p=>p<2^62-1)
  let Q := R.filter (fun p=>¬p<2^62-1)
  have ss : S⊆R := Finset.filter_subset _ _
  have qs : Q⊆R := Finset.filter_subset _ _
  have sub : S⊆mValues.toFinset.filter (fun p=>L≤p) := by
    intro p hp
    obtain ⟨k,eq⟩ := shape p (ss hp)
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mSmall (prime p (ss hp)) eq
       (Finset.mem_filter.mp hp).2),least p (ss hp)⟩
  have small : (∏p∈S,ElevenForest.BW (PP77DeepHeight.fast s p)) ≤
      ∏p∈mValues.toFinset.filter (fun p=>L≤p), ElevenForest.BW (PP77DeepHeight.fast s p) := by
    apply Finset.prod_le_prod_of_subset_of_one_le sub
    · intro p hp
      have h:= (prime p (ss hp)).two_le
      exact zero_le_one.trans (one_le_weight (h.trans (PP77DeepHeight.fast_ge s h)))
    · intro p hp _
      have h:=mValues_ge _ (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
      exact one_le_weight (h.trans (PP77DeepHeight.fast_ge s h))
  have far (p : Nat) (hp : p∈Q) : 2^62-2 < p := by
    have h := (Finset.mem_filter.mp hp).2
    omega
  have tail := Core243Large.dynamic_tail (x:=2^62-2) (R:=Q) (by decide)
    (fun p hp=>shape p (qs hp)) far
  have cv : (Core243Large.dyadicCeiling (2^62-2) : ℚ) /
      ((Core243Large.dyadicCeiling (2^62-2) : ℚ)-4) = (2^60 : ℚ)/(2^60-1) := by
    rw [show Core243Large.dyadicCeiling (2^62-2)=2^62 by decide +kernel]
    norm_num
  rw [cv] at tail
  have large : (∏p∈Q,ElevenForest.BW (PP77DeepHeight.fast s p)) ≤ ((2^60 : ℚ)/(2^60-1)) := by
    apply le_trans _ tail
    apply Finset.prod_le_prod
    · intro p hp
      have h := (prime p (qs hp)).two_le
      exact zero_le_one.trans (one_le_weight (h.trans (PP77DeepHeight.fast_ge s h)))
    · intro p hp
      have h := (prime p (qs hp)).two_le
      exact B_anti h (PP77DeepHeight.fast_ge s h)
  rw [←Finset.prod_filter_mul_prod_filter_not R (fun p=>p<2^62-1) (fun p=>ElevenForest.BW (PP77DeepHeight.fast s p))]
  apply mul_le_mul small large
  · apply Finset.prod_nonneg
    intro p hp
    have h := (prime p (qs hp)).two_le
    exact zero_le_one.trans (one_le_weight (h.trans (PP77DeepHeight.fast_ge s h)))
  · apply Finset.prod_nonneg
    intro p hp
    have h:=mValues_ge _ (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
    exact zero_le_one.trans (one_le_weight (h.trans (PP77DeepHeight.fast_ge s h)))
end PP77RootHeight

namespace PP77RootHeight
open Finset ElevenForest OMA.ElevenPartitionBridge OMA.ElevenRemainingWeight OMA.ElevenCensusReplay
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
private theorem empty_support {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))


def boundPrice (F : Nat) (E : Nat → Nat) (p : Nat) : Nat := min F (E p)
def sortedKeys (F : Nat) (E : Nat → Nat) (keys : List Nat) : List Nat :=
  keys.insertionSort (fun p q=>decide (boundPrice F E p ≤ boundPrice F E q))
def heights (F : Nat) (E : Nat → Nat) (keys : List Nat) : List Nat :=
  (sortedKeys F E keys).map (boundPrice F E)

theorem shifted_smooth {a z b : Nat} {O S R : Finset Nat} {es : List Entry} {C : Nat}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : Nat, p+1=2^k*3^j)
    (E : Nat → Nat) (major : ∀p,2≤p → p≤E p) :
    (∏p∈R,ElevenForest.BW (E p)) ≤ ∏j∈Icc 1 5,
      rootCap (smoothFloor C j) (count S j) (heights (smoothFloor C j) E (smoothList es j)) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps (fun p=>ElevenForest.BW (E p))]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    have hp5 := (st.future _ (sub (mem_filter.mp hp).1)).2
    have h:=major p (by omega)
    exact zero_le_one.trans (one_le_weight (by omega))
  · intro j hj
    let F:=smoothFloor C j
    have hf : 2≤F := ((by omega : 2≤C+1).trans (le_max_left _ _))
    let ks:=smoothList es j
    let sorted:=sortedKeys F E ks
    change _ ≤ rootCap F (count S j) (sorted.map (boundPrice F E))
    apply indexed_cap E (boundPrice F E) hf
    · intro p hp
      have raw : p∈ks := by simpa [sorted,sortedKeys] using hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp raw
      have lo := (cat.bounds _ (List.mem_filter.mp he).1).1
      exact ⟨le_min hf (lo.trans (major _ lo)), min_le_left _ _,min_le_right _ _⟩
    · unfold sorted sortedKeys
      simpa only [decide_eq_true_eq] using List.pairwise_insertionSort
        (r:=fun p q : Nat=>decide (boundPrice F E p≤boundPrice F E q)) ks
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := empty_support shape
      by_cases hi : p≤C
      · left
        suffices mem : p∈ks by simpa [sorted,sortedKeys] using mem
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        apply le_trans (b:=p) (max_le (by omega) (by omega))
        exact major _ ((st.future _ (sub hr)).1.two_le)

end PP77RootHeight

namespace PP77RootHeight
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenParentRapid OMA.ElevenReplayCap
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def finiteTail (s : Node) (L : Nat) : Ratio :=
  let ps := Core243Large.mValues.filter (fun p=>L≤p)
  ps.foldl (fun v p=>includePath v (PP77DeepHeight.fast s p)) ⟨2^60,2^60-1⟩

def tail (s : Node) (L : Nat) : Ratio :=
  if L>2305843009213693951 then
    let v:=Core243Large.mtDynamic (L-1)
    ⟨v.n,v.d⟩
  else finiteTail s L

private theorem path_value (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * ElevenForest.BW p := by
  simp [OMA.ElevenReplayCap.val,includePath,ElevenForest.BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem fold_value {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

set_option maxHeartbeats 1000000 in
theorem tail_bound (s : Node) (L : Nat) (R : Finset Nat)
    (prime : ∀p∈R,p.Prime) (shape : ∀p∈R,∃ k : Nat,p+1=2^k)
    (least : ∀p∈R,L≤p) :
    (∏p∈R,ElevenForest.BW (PP77DeepHeight.fast s p)) ≤ val (tail s L) := by
  unfold tail
  split
  · rename_i h
    change _ ≤ (Core243Large.mtDynamic (L-1)).val
    apply le_trans _ (Core243Large.mersenne_dynamic (L-1) R prime shape (fun p hp=>by have := least p hp; omega))
    apply Finset.prod_le_prod
    · intro p hp; exact zero_le_one.trans (one_le_weight ((prime p hp).two_le.trans (PP77DeepHeight.fast_ge _ (prime p hp).two_le)))
    · intro p hp; exact B_anti (prime p hp).two_le (PP77DeepHeight.fast_ge _ (prime p hp).two_le)
  · unfold finiteTail
    let xs:=Core243Large.mValues.filter (fun p=>decide (L≤p))
    change _ ≤ OMA.ElevenReplayCap.val (xs.foldl (fun v p=>includePath v (PP77DeepHeight.fast s p)) ⟨2^60,2^60-1⟩)
    rw [fold_value xs _ (fun p=>ElevenForest.BW (PP77DeepHeight.fast s p)) (by
      intro v p hp
      have gt:=mValues_ge p (List.mem_filter.mp hp).1
      exact path_value _ ((show 1≤p by omega).trans (PP77DeepHeight.fast_ge s gt)))]
    have nd : xs.Nodup := mValues_nodup.filter _
    rw [← List.prod_toFinset _ nd]
    have members : xs.toFinset=Core243Large.mValues.toFinset.filter (fun p=>L≤p) := by
      ext p; simp [xs]
    rw [members,mul_comm]
    have c : OMA.ElevenReplayCap.val (⟨2^60,2^60-1⟩ : Ratio) = (2^60 : ℚ)/(2^60-1) := by norm_num [OMA.ElevenReplayCap.val]
    rw [c]
    exact shifted_mersennes s _ _ prime shape least

def heightCap (ps : List Nat) (s : Node) (C : Nat) (v : Ratio) (j : Nat) : Ratio :=
  let b:=s.parts.count j
  if b=0 then v else
    let F:=max (C+1) (2*3^j-1)
    let keys:=OMA.ElevenCensusReplay.smoothList ps s.openPrimes j
    let hs:=heights F (PP77DeepHeight.fast s) keys
    let us:=hs.take b
    (List.replicate (b-us.length) F).foldl includePath (us.foldl includePath v)

private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map ElevenForest.BW).prod * ElevenForest.BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (ElevenForest.BW x * ·) (ih l)

theorem height_value (ps : List Nat) (s : Node) (C j : Nat) (v : Ratio)
    (bound : ∀p∈ps,2≤p) (c1 : 1≤C) :
    val (heightCap ps s C v j)=val v * rootCap (max (C+1) (2*3^j-1)) (s.parts.count j)
        (heights (max (C+1) (2*3^j-1)) (PP77DeepHeight.fast s) (OMA.ElevenCensusReplay.smoothList ps s.openPrimes j)) := by
  let b:=s.parts.count j
  let F:=max (C+1) (2*3^j-1)
  let ks:=OMA.ElevenCensusReplay.smoothList ps s.openPrimes j
  let hs:=heights F (PP77DeepHeight.fast s) ks
  have f2 : 2≤F := (by omega : 2≤C+1).trans (le_max_left _ _)
  by_cases zero : b=0
  · simp [heightCap,show s.parts.count j=0 from zero,rootCap]
  · have nonzero : s.parts.count j≠0 := zero
    simp only [heightCap,nonzero,if_false]
    change val ((List.replicate (b-(hs.take b).length) F).foldl includePath
         ((hs.take b).foldl includePath v)) = val v*rootCap F b hs
    rw [fold_value _ includePath ElevenForest.BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact path_value a (eq ▸ (by omega : 1≤F)))]
    rw [fold_value _ includePath ElevenForest.BW (by
      intro a p hp
      have m : p∈hs := List.mem_of_mem_take hp
      obtain ⟨key,hk,rfl⟩:=List.mem_map.mp m
      have raw : key∈ks := by simpa [sortedKeys] using hk
      have lo := bound key (List.mem_filter.mp raw).1
      exact path_value a ((show 1≤2 by decide).trans (le_min f2 (lo.trans (PP77DeepHeight.fast_ge s lo)))))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

end PP77RootHeight

namespace OMA.ElevenParentRapid
open ElevenCensusReplay

abbrev Prices := List (Nat×Nat)

def spent (s : Node) (p : Nat) := s.openPrimes.filter (fun r => (p+1)%r==0)

def lowerAt (xs : Prices) (r n : Nat) :=
  xs.map (fun (q,L)=>if r==q then (q,min L n) else (q,L))

def bestSlot (D : List Nat) (xs : Prices) : Option (Nat×Nat) :=
  xs.foldl (fun best x => if D.contains x.1 then
    match best with
    | none => some x
    | some y => if x.2 < y.2 then some x else best
    else best) none

def prices (s : Node) (ps : List Nat) (C : Nat) : Prices :=
  let rs:=ps.map (fun p=>(spent s p,PP77DeepHeight.fast s p))
  let base:=s.openPrimes.map (fun r=>(r,C+1))
  let unary:=rs.foldl (fun acc x=>match x.1 with
    | [r]=>lowerAt acc r x.2 | _=>acc) base
  rs.foldl (fun acc x=>match x.1 with
    | _::_::_ => match bestSlot x.1 acc with
                  | some (r,_)=>lowerAt acc r x.2
                  | none=>acc
    | _=>acc) unary

def coverage (s : Node) (ps : List Nat) (C : Nat) (P : Prices) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  ps.all (fun p=> (spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && L ≤ PP77DeepHeight.fast s p))

def upper (s : Node) (ps : List Nat) (first C : Nat) (P : Prices) : Ratio :=
  let start:=P.foldl (fun v x=>includePath v x.2) (PP77RootHeight.tail s first)
  [1,2,3,4,5].foldl (PP77RootHeight.heightCap ps s C) start

def cut (s : Node) (x C : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=prices s ps C
  let v:=upper s ps x C P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    coverage s ps C P

def keep (s : Node) (hi C : Nat) : List Nat→List Nat
  | []=>[]
  | x::xs=>if hi < x || cut s x C xs then [] else x::keep s hi C xs

def run (side : Bool) (scale : Nat) : Nat→Node→Bool
  | 0,_=>false
  | k+1,s=>
    let N:=2^s.twos
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ C+1 then false else
    (keep s hi C (ElevenCensusReplay.choices side s (floor s) C)).all (fun p=>run side scale k (after s p))

end OMA.ElevenParentRapid

namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenParentRapid
theorem rapid_upper_value {a s S x xs C} (r : ElevenReplaySound.Realizes side a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (P : Prices) (F : Nat→Nat) (hP : P.map Prod.fst=s.openPrimes)
    (hF : ∀w∈P,F w.1=w.2) (pos : ∀w∈P,2 ≤ w.2) :
    val (upper s (x::xs) x C P)=(∏r∈s.openPrimes.toFinset,BW (F r))*
      ((∏ j ∈ Icc 1 5,rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
        (PP77RootHeight.heights (ElevenRemainingWeight.smoothFloor C j) (PP77DeepHeight.fast s) (ElevenRemainingWeight.smoothList ((x::xs).map (tag s)) j)))*val (PP77RootHeight.tail s x)) := by
  let vs:=x::xs
  let rs:=vs.map (tag s)
  have bounds (p : Nat) (hp : p∈vs) : 2 ≤ p ∧ p ≤ C := cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds x (by simp [vs])
  let sm:=fun j=>rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
    (PP77RootHeight.heights (ElevenRemainingWeight.smoothFloor C j) (PP77DeepHeight.fast s) (ElevenRemainingWeight.smoothList rs j))
  have jset : ([1,2,3,4,5]:List Nat).toFinset=Icc 1 5 := by decide
  have valJ (j : Nat) (hj : j∈([1,2,3,4,5]:List Nat)) (v : Ratio) :
      val (PP77RootHeight.heightCap vs s C v j)=val v*sm j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [PP77RootHeight.height_value vs s C j v (fun p hp=>(bounds _ hp).1) (by omega)]
    simp only [sm,rs,rapid_smooth_tags,r.counts j (mem_Icc.mp jmem).1,ElevenRemainingWeight.smoothFloor]
  have jint:=List.prod_toFinset sm (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have ws : P.map (fun q=>BW q.2)=s.openPrimes.map (fun r=>BW (F r)) := by
    rw [←hP,List.map_map]
    apply List.map_congr_left
    intro q hq
    simp [hF q hq]
  have sint:=List.prod_toFinset (fun r=>BW (F r)) r.nodup
  unfold upper
  rw [rapid_fold_factor _ (PP77RootHeight.heightCap vs s C) sm (fun v j hj=>valJ j hj v),←jint]
  rw [rapid_fold_factor _ _ (fun w : Nat×Nat => BW w.2) (fun v w hw=>rapid_inc_val v (by have h:=pos w hw; omega)),
    ws,←sint]
  change _ = (∏r∈s.openPrimes.toFinset,BW (F r))*((∏j∈Icc 1 5,sm j)*_)
  ring
end OMA.ElevenReplayCap

namespace OMA.ElevenParentRapid
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem lift_prices (xs : List (Nat×Nat)) (nd : (xs.map Prod.fst).Nodup) :
    ∃F : Nat→Nat, ∀x ∈ xs,F x.1=x.2 := by
  induction xs with
  | nil => exact ⟨fun _=>0,by simp⟩
  | cons x xs ih =>
    have hh := List.nodup_cons.mp nd
    obtain ⟨F,H⟩ := ih hh.2
    refine ⟨fun r => if r=x.1 then x.2 else F r,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simp
    · have ne : y.1≠x.1 := fun h=> hh.1 (List.mem_map.mpr ⟨y,hy,h⟩)
      simpa [ne] using H y hy

theorem coverage_bound {a s S x xs C} (r : Realizes side a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (within : ∃p∈S,p ≤ C) (P : Prices) (guard : coverage s (x::xs) C P=true) :
    (∏p∈S,AW p)  ≤  ElevenReplayCap.val (upper s (x::xs) x C P) := by
  classical
  simp only [coverage,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at guard
  obtain ⟨⟨rep,good⟩,cover⟩:=guard
  obtain ⟨F,desc⟩:=lift_prices P (rep ▸ r.nodup)
  have pos (w) (hw : w∈P) : 2 ≤ w.2 ∧ w.2 ≤ C+1 := by simpa using good w hw
  have get {t} (ht : t∈s.openPrimes.toFinset) : ∃w∈P,w.1=t :=
    List.mem_map.mp (rep ▸ List.mem_toFinset.mp ht)
  have lower (t) (ht : t∈s.openPrimes.toFinset) : 2 ≤ F t := by
    obtain ⟨w,hw,rfl⟩:=get ht
    rw [desc _ hw]; exact (pos _ hw).1
  have ch {p} (hp : p∈ElevenMinimalRoots.roots S) (hn : (used p).Nonempty) :
      ∃t∈used p,F t ≤ PP77DeepHeight.fast s p := by
    have mem := (mem_filter.mp hp).1
    have old := root_old r hp
    obtain ⟨t,ht⟩:=hn
    have ot := old ht
    obtain ⟨w,hw,wt⟩:=get ot
    by_cases hi : p ≤ C
    · have v:=cat.cover _ mem hi old
      obtain ⟨q,hq,eq⟩:=List.mem_map.mp v
      have equ : q=p := congrArg ElevenRemainingWeight.Entry.p eq
      subst q
      have ok := cover p hq
      have spentt : t∈spent s p := List.mem_filter.mpr ⟨List.mem_toFinset.mp ot,
        beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (used_iff.mp ht).2.2.2)⟩
      have ne : ¬(spent s p).isEmpty=true := by
        intro hh
        rw [List.isEmpty_iff.mp hh] at spentt
        simp at spentt
      have alt := (Bool.or_eq_true_iff.mp ok).resolve_left ne
      obtain ⟨u,hu,check⟩:=List.any_eq_true.mp alt
      have ck : (p+1)%u.1=0 ∧ u.2 ≤ PP77DeepHeight.fast s p := by simpa using check
      have ho : u.1∈s.openPrimes.toFinset := List.mem_toFinset.mpr (rep ▸ List.mem_map.mpr ⟨u,hu,rfl⟩)
      obtain ⟨prime,gt⟩:=r.state.old _ ho
      exact ⟨u.1,used_iff.mpr ⟨prime,by omega,by omega,Nat.dvd_of_mod_eq_zero ck.1⟩,
        (desc _ hu).trans_le ck.2⟩
    · have eq := desc _ hw
      have large:= (r.state.future _ mem).2
      have ef:=PP77DeepHeight.fast_ge s (p:=p) (by omega)
      exact ⟨t,ht,by rw [←wt,desc _ hw]; have h:=(pos _ hw).2; omega⟩
  have hh:=cat.bounds (tag s x) (List.mem_map.mpr ⟨x,by simp,rfl⟩)
  have lo := ElevenRemainingWeight.first_lower r.state cat within
  rw [rapid_upper_value r cat P F rep desc (fun _ h=>(pos _ h).1)]
  apply owned_forest r F _ _ lower (fun _ hp use=>ch hp use)
  · intro R sub sm
    exact PP77RootHeight.shifted_smooth r.state cat (by omega)
      (bounded_cost (r.state.total.le.trans r.small)) sub sm (PP77DeepHeight.fast s) (fun _ hp=>PP77DeepHeight.fast_ge s hp)
  · intro R sub h
    apply PP77RootHeight.tail_bound s x R (fun p hp=>(r.state.future _ (sub hp)).1) h
    intro p hp
    exact lo p (sub hp)

end OMA.ElevenParentRapid

/-! The guided prefix and chunk proofs are adapted from the registered
37/23/31 two-and-two certificate. The candidate catalogue may retain
composites, and any rejected candidate must pass a sound compositeness check.
The original cut uses the unshifted weight when the parent estimate is
disabled, including states with an open 19. -/



/-! Bound all dyadic rows formed by adjoining any subset of later prime suppliers. -/
/- The complete dyadic row enumerator and its equivalence proof are from the merged two-and-two prime-forest certificate, PR 67114. Each row below has been recomputed for the new residual state. -/
namespace OMA.ElevenCensusReplay
def choicesReference (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

section
open Core243Event

def scan (lo hi : ℕ) (accept : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1,z =>
    if z≤hi+1 then
      let tail := scan lo hi accept k (2*z)
      let p := z-1
      if lo<p && accept p then p::tail else tail
    else []

private theorem scan_eq (lo hi : ℕ) (accept : ℕ → Bool) (k z : ℕ) :
    scan lo hi accept k z = ((doubles (hi+1) k z).map (fun z=>z-1)).filter
      (fun p=>decide (lo<p ∧ p≤hi) && accept p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    by_cases h : z≤hi+1
    · have hle : z-1≤hi := by omega
      simp only [scan,doubles,h,if_true,List.map_cons,List.filter_cons,hle,and_true,ih]
    · simp only [scan,doubles,h,if_false,List.map_nil,List.filter_nil]

def baseline (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let accept := fun p=> !(excluded present).contains p && validShape s.parts p && !excludesComposite p
  let all := (products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>scan (lo-1) hi accept 128 (2*(3^j*d))))
  all.insertionSort (·≤·)

theorem baseline_eq_reference (present : Bool) (s : Node) (lo hi : ℕ) :
    baseline present s lo hi=choicesReference present s lo hi := by
  simp only [baseline,choicesReference,candidates,shifts,List.filter_filter,List.map_flatMap,List.filter_flatMap,scan_eq,Bool.and_comm]

/- Check common finite rows of dyadic multiples once. The cached list equals the
unmodified compositeness filter on its certified range. All other rows and
larger bounds use the original scan. -/
namespace RowCache
inductive Cache where
  | nil
  | node (d hi : Nat) (keep : List Nat) (left right : Cache)

def lookup (d : Nat) : Cache → Option (Nat×List Nat)
  | .nil => none
  | .node v hi ps left right =>
    if d < v then lookup d left else if v < d then lookup d right else some (hi,ps)

private def row (d k : Nat) (exps : List Nat) (left right : Cache) : Cache :=
  .node d (2^(k+1)*d-2) (exps.map (fun j => 2^j*d-1)) left right

private def leaf (d k : Nat) (exps : List Nat) : Cache := row d k exps .nil .nil

private def B0 : Cache := (row 761 54 [22,30,38] (row 487 47 [5,29] (leaf 431 45 [2,6]) (row 751 41 [3,13,21,31,39] (row 563 41 [2,4,14,16,18,20] .nil (leaf 657 34 [5,10,16,29,30])) .nil)) (row 1151 43 [2,10] (row 1123 55 [7,19] (leaf 843 32 [2,4,6,7,10,20,24,28]) (row 1149 32 [1,5,23,25,32] (leaf 1143 29 [4,12,19]) .nil)) (row 1523 44 [2,14,24] (leaf 1461 21 [2,5,6]) (leaf 1723 45 [7,35]))))
private def B1 : Cache := (row 4453 38 [7,35] (row 3369 33 [1,3,9,13,15] (row 2283 36 [4,7,8,22,32] .nil (row 2927 29 [4] (leaf 2529 22 [3,7,12,19,21]) .nil)) (row 3371 43 [30,38] .nil (row 3431 33 [2] .nil (leaf 4391 31 [6,22])))) (row 4603 42 [] (leaf 4569 23 [1,3,9,11]) (row 6007 32 [13,29] (row 5843 37 [2,4,6,10,12,34] .nil (leaf 5853 33 [7,14,16,23])) (leaf 6091 31 [5,11,19,23,29]))))
private def B2 : Cache := (row 6143 56 [2,8,12,14,38,42] B1 (row 7747 47 [1,13,37] (leaf 6737 30 [2,4,28]) .nil))
private def B3 : Cache := (row 1951 52 [3,7,11,17,21,23,27,29,33,51] B0 B2)
private def B4 : Cache := (row 8191 50 [1,5,7,37,41] B3 (row 13487 45 [8,18,36] (row 9343 48 [15] (row 9271 42 [1,3,15,31,37] (row 9007 31 [1,13,25] (leaf 8783 29 [4,8,10]) (leaf 9137 36 [4,6,12,16])) .nil) (leaf 13359 17 [1,3,7])) (row 16381 54 [11,43,47] (row 15583 41 [7,31] (row 15493 38 [7] (leaf 13807 35 [21,33]) .nil) (leaf 15607 35 [5])) .nil)))
private def B5 : Cache := (row 383 52 [2,8,12,16,38,46,52] (row 73 60 [7,11,19] (row 1 56 [1,2,3,5,7,13,17,19,31] .nil (row 61 54 [3,5,9,13,17,19,25,39] (row 3 54 [1,2,3,4,6,7,11,18,34,38,43] .nil (row 9 40 [1,3,7,13,15,21] .nil (leaf 47 51 [4,14]))) .nil)) (row 219 40 [7] (row 127 61 [25] .nil (leaf 183 35 [4,11,22,31])) (row 281 54 [2,38] .nil (leaf 381 46 [1,2,7,9,11,17,21,27])))) B4)
private def B6 : Cache := (row 23363 43 [6,18,26] (row 20513 46 [2,10,16] (row 18541 40 [7,9,13,15,17,23,27,29,37] (row 18287 31 [8,12,18] (leaf 18013 34 [3]) (leaf 18429 41 [1,7,19,20])) (leaf 20231 28 [2,10])) (row 22889 42 [] (leaf 21023 35 [6,18]) (leaf 23241 28 [5,19]))) (row 27959 35 [8] (row 24571 36 [5,23,35] (leaf 23371 36 [5,19]) (row 24573 29 [3,16,24] .nil (row 26951 30 [26] .nil (leaf 27813 21 [15])))) (row 28031 41 [6,10,14,30,38] (leaf 28029 30 [5,7,25]) .nil)))
private def B7 : Cache := (row 36767 41 [] (row 35687 43 [4] (row 35551 39 [3,11,21,31] (leaf 31463 27 [4,14]) .nil) (row 36551 33 [2,6] (row 35767 33 [] .nil (leaf 36527 28 [])) .nil)) (row 48641 43 [42] (row 46749 22 [1,8,9,13,21] (row 41351 30 [6] (row 40461 22 [17] (leaf 36857 24 [4,10,12,18]) .nil) (leaf 46479 16 [1,3,7,13,15])) (row 46751 33 [2,14,22,26] .nil (leaf 46831 24 [13,19]))) (row 48767 45 [6,26,40] .nil (row 49143 33 [3,23,24] .nil (leaf 51423 21 [7])))))
private def B8 : Cache := (row 31231 46 [45] B6 B7)
private def B9 : Cache := (row 92957 32 [6,18,26,30] (row 82051 33 [3] (row 81979 43 [9,21,25,27,37] (row 80923 28 [11,15] .nil (leaf 80981 35 [2,14])) .nil) (row 84023 27 [18] (leaf 83877 14 [2,5]) (leaf 84093 22 [3,6,7,10,22]))) (row 93693 20 [2,3,7,12,14] (row 93497 32 [2,6,22] (leaf 93487 34 []) (leaf 93503 22 [])) (leaf 95377 34 [1])))
private def B10 : Cache := (row 74167 33 [13,21] (row 61539 22 [1] (row 55553 47 [38] (row 54737 34 [2,14,18] .nil (leaf 54823 33 [])) (leaf 55623 19 [7])) (row 61849 39 [] .nil (row 73713 18 [6,7,11,12,15] (row 71501 27 [6,14] (leaf 70089 26 [1,4,5,9,16]) (leaf 73091 32 [2])) (leaf 73727 34 [8,24])))) B9)
private def B11 : Cache := (row 98047 44 [] B10 (row 107623 44 [19] (row 107061 24 [3,5,9,10,13] (leaf 106653 14 [2,8,14]) .nil) (row 107903 34 [2,4,16] (leaf 107791 29 [7,11]) (row 111179 32 [] .nil (leaf 123077 28 [6,10,22])))))
private def B12 : Cache := (row 125779 39 [3,7,29,37] B11 (row 131071 44 [5,9,19,23] .nil (row 143743 31 [3,27] (row 142423 38 [] (leaf 136847 36 [2,32]) (leaf 142621 35 [3,27])) (row 145923 25 [4,8] (leaf 144103 25 [7,11]) (row 146203 25 [11] (leaf 146191 26 [1,23]) (leaf 147429 26 [9]))))))
private def B13 : Cache := (row 53951 39 [10] B8 B12)
private def B14 : Cache := (row 218821 35 [1] (row 195071 37 [6,22] (row 187003 31 [7,23] (row 166659 30 [3,7,9,27] (leaf 161853 14 [3,7,12]) .nil) (row 190753 42 [23] .nil (leaf 194911 29 [7,25]))) (row 196583 32 [4,12,24] .nil (row 209897 28 [] .nil (leaf 213841 30 [1,21])))) (row 247777 27 [5,25] (row 220543 37 [] (leaf 218947 34 [5,13,17,25]) (row 246083 30 [10,12,18,26] (leaf 242653 32 []) (leaf 246153 18 [2,3,4,6,7]))) (leaf 249727 42 [9,13])))
private def B15 : Cache := (row 365737 32 [] (row 294141 14 [5,11,13] (row 292223 30 [10] (leaf 284407 34 [5,21]) (row 292367 24 [6,18] (leaf 292363 24 []) (leaf 292381 33 [13,21,25]))) (row 323431 19 [] (row 322869 18 [1] (leaf 294911 30 []) .nil) (row 336019 31 [11,25,27] (row 335507 24 [12,14] (leaf 323711 23 []) .nil) .nil))) (row 374723 35 [6,12,18,24] (row 370607 31 [6,10,16] .nil (leaf 371831 23 [6,22])) (leaf 374771 38 [])))
private def B16 : Cache := (row 262111 42 [1,21,31] B14 B15)
private def B17 : Cache := (row 437641 27 [25] (row 427963 30 [11] (row 393213 19 [10,18,19] (leaf 393143 42 [28,34]) (row 427681 31 [3,7] (row 426611 27 [] (leaf 410541 13 [1,6]) .nil) .nil)) (row 431611 33 [13,23,25] (row 428117 29 [2,6,8,18] .nil (leaf 431229 8 [4])) .nil)) (row 448439 38 [12,16] (row 445001 31 [2,6] (leaf 438623 24 [2,6,10,16]) .nil) (row 499423 31 [7] (leaf 448509 25 [8,9,23]) .nil)))
private def B18 : Cache := (row 499651 40 [13,17,25,27,29,39] B17 (row 524221 46 [19,27] (row 499711 35 [7,27,31,33] .nil (leaf 503407 24 [])) .nil))
private def B19 : Cache := (row 374783 33 [4,6,22] B16 B18)
private def B20 : Cache := (row 741701 30 [10] (row 656407 33 [1,9,13,25] (row 645737 32 [2] .nil (leaf 647417 20 [14])) (row 667001 26 [18] (leaf 657511 22 []) (leaf 732401 21 [2,14,18]))) (row 749543 35 [6,14,24,30] (row 747871 34 [15,29] (leaf 743711 24 [14]) (leaf 749181 11 [1,9])) (row 770047 25 [17,21] (leaf 762889 19 [5,7,13]) .nil)))
private def B21 : Cache := (row 780161 39 [2,6,30,38] B20 (leaf 780287 30 [8,18]))
private def B22 : Cache := (row 597943 39 [] (row 570991 37 [13,37] (row 569923 35 [] (row 565531 28 [] (leaf 547387 27 [1,13,25]) .nil) (leaf 569983 27 [])) (row 584581 33 [21,29] (leaf 584447 28 [10]) (leaf 584767 29 []))) B21)
private def B23 : Cache := (row 896927 33 [2,20] (row 822707 30 [2,18] (row 786431 39 [] (leaf 786333 19 [7,15]) .nil) (row 863231 36 [2,6,10,18] (row 854603 38 [14] (leaf 839101 32 [9]) (leaf 856487 35 [10,12,18])) (leaf 875911 31 [1,5,7,17,25]))) (row 1048447 40 [1,13,17] (row 1040257 40 [17] (row 999241 32 [5,9] (leaf 984551 26 []) (row 1006231 33 [7,13] .nil (leaf 1007911 26 [15]))) .nil) .nil))
private def B24 : Cache := (row 786271 34 [11,17,25] B22 B23)
private def B25 : Cache := (row 524287 42 [1,5,29] B19 B24)
private def B26 : Cache := (row 149503 43 [23] B13 B25)
private def B27 : Cache := (row 17141 42 [10] B5 B26)
private def B28 : Cache := (row 1186561 40 [13,17,23,25] (row 1143889 22 [1,11,17] (row 1137559 34 [9,15,29] (row 1130989 20 [3,5] (row 1115507 24 [] .nil (leaf 1124169 21 [3,20])) (leaf 1131001 22 [15])) (leaf 1139311 26 [3,5,15,19,21,25])) (row 1149943 34 [3,15,27] .nil (leaf 1178623 30 [19,23]))) (row 1251293 29 [4] (row 1195813 43 [7,23] .nil (row 1233871 23 [3,21] .nil (leaf 1234091 21 [6]))) (row 1293973 29 [] (leaf 1283889 9 []) (row 1311203 28 [10,20] (leaf 1294823 23 [4,10,18]) .nil))))
private def B29 : Cache := (row 1312813 28 [11,27] B28 (row 1568767 48 [5,17] (row 1495231 32 [3,13] (row 1484711 36 [2,6,14,18,30] (leaf 1345317 13 [4]) .nil) (row 1498953 18 [4,11,14] (row 1498361 27 [] .nil (leaf 1498831 21 [5,7,21])) (leaf 1499133 19 [10]))) .nil))
private def B30 : Cache := (row 1726183 37 [23,35] (row 1705499 28 [4,12,16] (row 1572861 19 [1,9,11,19] (leaf 1572663 25 [20,22]) .nil) (row 1712849 26 [] (row 1709769 16 [8,12] (leaf 1706083 28 []) (row 1709951 30 [2,6] .nil (leaf 1712467 26 [1]))) (leaf 1712973 20 [6]))) (row 1994623 28 [7,11] (row 1793983 33 [3] (row 1726447 41 [1,25] .nil (row 1793683 28 [3,11] (leaf 1753489 26 [9,11,17,21]) (leaf 1793829 16 [1,3,16]))) (row 1983103 30 [] (row 1982089 27 [] (leaf 1979041 29 [23]) .nil) .nil)) (leaf 2080387 34 [5,13])))
private def B31 : Cache := (row 2301671 41 [10,26] (row 2176907 29 [10,12] .nil (row 2242787 27 [2,4,10] (row 2190973 41 [31] .nil (leaf 2227447 20 [])) (row 2248447 36 [21,25] (leaf 2242847 25 [8,14,20]) (leaf 2279863 23 [3,23])))) (row 2358911 38 [] (row 2352769 28 [1,11,13] (row 2339327 32 [] (row 2334767 27 [] .nil (leaf 2339263 25 [3,7,15,19,23])) (leaf 2340483 33 [2,7,10,16,32])) .nil) (row 2373247 37 [1] .nil (row 2569337 21 [] .nil (leaf 2582947 26 [9,13])))))
private def B32 : Cache := (row 2096893 34 [] B30 B31)
private def B33 : Cache := (row 1572607 37 [13] B29 B32)
private def B34 : Cache := (row 3120517 23 [1] (row 2625383 37 [2,4,8,14,16,20] .nil (row 2967101 36 [] (row 2690783 29 [24] (leaf 2684063 22 [18]) (leaf 2966317 22 [5])) (row 2974787 32 [6,8,18] (leaf 2968117 29 [1,25]) (row 2991641 24 [] .nil (leaf 2996537 19 [2,8,14]))))) (row 3121087 34 [] (row 3120643 37 [] .nil (leaf 3120771 19 [3,11,13,14])) (row 3137153 33 [6,10,14,20,24] .nil (row 3145327 35 [9] .nil (leaf 3145341 11 [1,7])))))
private def B35 : Cache := (row 3550793 28 [2] (row 3452671 34 [23] (row 3145721 29 [6] .nil (row 3425951 37 [2,26] (row 3291011 27 [10] (leaf 3290827 28 [5]) (leaf 3418663 18 [])) .nil)) (row 3452923 38 [] (leaf 3452893 28 [7]) .nil)) (row 3587657 30 [6,12] (row 3578369 33 [] (row 3559937 33 [2,4,20] (leaf 3559683 18 []) .nil) (leaf 3587439 26 [15])) (row 3966337 31 [9] (row 3587707 31 [5,17] .nil (leaf 3587711 24 [])) (row 3995647 30 [] (leaf 3989017 31 [17]) (row 3995801 20 [2] .nil (leaf 4026833 24 [2,16]))))))
private def B36 : Cache := (row 3145719 24 [1,11,13] B34 B35)
private def B37 : Cache := (row 4706301 33 [7,13,15,17] (row 4603061 35 [] (row 4378823 31 [2,8,10] (leaf 4353533 26 [18,24]) (row 4514977 30 [1,5,21,25] (leaf 4485693 15 [6]) .nil)) (row 4705537 33 [5,29] (row 4681471 31 [9,15,17,27] (row 4674823 28 [7] (leaf 4669409 22 []) .nil) (row 4681727 33 [4,14,16,32] (leaf 4681631 20 [2,10]) .nil)) .nil)) (row 5165521 30 [3,5,9,23,29] (row 4746493 34 [7] (leaf 4717821 19 [1,9,13]) (leaf 5138647 22 [])) (row 5210021 32 [6,14] (row 5169169 31 [5,13,17] .nil (leaf 5178549 16 [3])) (row 5933819 25 [8,12] (leaf 5260109 25 [4,8,16,20]) (row 5980867 25 [] (leaf 5949247 23 [5]) (leaf 5983807 27 []))))))
private def B38 : Cache := (row 7157503 30 [3] (row 7101203 29 [6,12] (row 6905013 18 [2,8,15] (row 6899663 26 [] (leaf 6899657 26 [4,18,24]) (leaf 6904451 20 [])) (row 7006303 26 [] (leaf 7003921 22 []) (leaf 7060211 22 []))) (row 7157431 24 [7] (row 7110023 20 [8] .nil (leaf 7119743 20 [2,16])) .nil)) (row 7876149 19 [7] (row 7856479 25 [5,17] (row 7815453 13 [6,10] (leaf 7763603 25 [4,16]) .nil) .nil) (row 7977547 28 [] (row 7876711 25 [25] .nil (row 7876927 27 [13] .nil (leaf 7928863 31 [19]))) .nil)))
private def B39 : Cache := (row 6898589 21 [] (row 6291437 32 [6,10,18] (row 6273923 32 [4,12,22] (row 6241161 15 [1,3,9] (leaf 6233351 20 [10,18]) .nil) (row 6290681 29 [26] (leaf 6290679 15 [1,9,11]) .nil)) (row 6716273 31 [14] (row 6565003 27 [27] (leaf 6530721 11 [2,10]) (leaf 6582143 33 [])) (row 6851777 32 [12] (leaf 6824551 24 [3,11,13,15]) .nil))) B38)
private def B40 : Cache := (row 6152191 31 [3,5,11,17,23,27] B37 B39)
private def B41 : Cache := (row 4194271 36 [3,15] B36 B40)
private def B42 : Cache := (row 2605151 28 [2,10,22,26] B33 B41)
private def B43 : Cache := (row 9568183 29 [] (row 9412511 32 [2,18] (row 9361931 34 [6,14,18,26] (row 9357311 27 [] .nil (leaf 9361929 18 [8,13])) (row 9410693 19 [10] (leaf 9363329 17 []) (leaf 9411459 17 [1,5,11]))) (row 9492991 30 [15,23] (leaf 9435641 33 []) .nil)) (row 10358783 28 [2,4] (row 10331527 25 [1] (row 9989831 29 [10] .nil (leaf 10277221 21 [1,21])) (leaf 10350061 21 [17])) (row 10420603 38 [27] (leaf 10411333 22 [19]) (row 10492189 22 [1,5] .nil (leaf 10493239 20 [17])))))
private def B44 : Cache := (row 9199543 26 [] (row 7995391 34 [1,5,11,19,21] .nil (row 8775911 28 [14] (row 8772331 23 [1] .nil (leaf 8773229 27 [16])) (row 9119683 27 [3,7,11] .nil (leaf 9198493 21 [])))) B43)
private def B45 : Cache := (row 11992703 28 [6,18,22] (row 11961473 29 [6,28] (row 10735873 24 [7] (row 10671943 20 [7,19] (row 10584389 22 [] (leaf 10519519 18 [3,9,11]) .nil) (leaf 10735107 15 [2,8,13])) (row 11876927 18 [4,6,8] .nil (leaf 11899331 27 []))) (row 11984993 27 [10] (leaf 11961847 20 [1]) (leaf 11991563 24 [4,14]))) (row 12451969 35 [3,13,17,23] .nil (row 12465941 34 [26] .nil (leaf 12482321 32 [30]))))
private def B46 : Cache := (row 13703681 22 [] (row 13668121 30 [9,11] (row 13137031 23 [3,7] (row 12582813 17 [7,8] (leaf 12581357 31 [20]) .nil) (row 13651097 31 [2,16,20] .nil (leaf 13651219 19 []))) (leaf 13703527 30 [13])) (row 14240183 23 [18] (row 13797247 25 [] (leaf 13703803 29 [19]) (row 14229389 22 [8,20] (leaf 13809183 18 [15,18]) (leaf 14239747 22 []))) (row 15973933 28 [] (row 14350631 26 [] (leaf 14350559 21 []) (leaf 14351863 26 [])) (leaf 15988771 25 []))))
private def B47 : Cache := (row 12484543 27 [] B45 B46)
private def B48 : Cache := (row 10501531 37 [17,27] B44 B47)
private def B49 : Cache := (row 18986881 36 [3] (row 18822917 27 [10,26] (row 18395863 35 [11] (row 18230071 23 [] (leaf 17800823 28 [2,4,28]) (leaf 18255361 23 [5,9,11,15])) (row 18677761 21 [3,9] .nil (leaf 18821769 14 [4]))) (row 18874367 31 [2,10] (row 18874313 28 [2,6,10,16,24] (leaf 18874111 24 [5]) .nil) .nil)) (row 19134103 30 [7] .nil (row 20137937 21 [2,8,10,20] (row 20020687 25 [] (leaf 19741933 24 [7]) .nil) (row 20716543 31 [7,11,19] (row 20663233 29 [] (leaf 20509711 20 []) .nil) (leaf 20717287 26 [5,9,25])))))
private def B50 : Cache := (row 23983247 25 [2] (row 23923693 28 [3,7] (row 21342499 18 [3,13] (row 21331591 26 [25] (leaf 21051281 26 [6]) (leaf 21332279 19 [16])) (row 23732909 24 [8] (leaf 21525071 26 []) .nil)) (leaf 23982271 29 [1,9,17,23])) (row 24948263 22 [2] (row 23986111 34 [3] .nil (leaf 23986173 16 [2])) (row 24952831 32 [23] .nil (leaf 24966041 25 []))))
private def B51 : Cache := (row 21005311 44 [5,19,21] B49 B50)
private def B52 : Cache := (row 17552383 32 [27] (row 16777183 45 [] (row 16646017 34 [1,9] (leaf 16099711 20 [15]) .nil) (row 17526661 23 [1,3,13,15,19] (leaf 17515291 27 [1,3,7,13,23]) .nil)) B51)
private def B53 : Cache := (row 15990781 36 [] B48 B52)
private def B54 : Cache := (row 33288097 25 [] (row 31981567 38 [] (row 31977481 33 [5,11,23,29] (row 31715329 23 [] (row 31252541 21 [] .nil (row 31504593 13 [] .nil (leaf 31507603 19 [7]))) (row 31965977 23 [] (row 31959331 27 [1,5,11,13,15,19,21] (leaf 31947793 21 [3]) .nil) (leaf 31975711 26 [7,19]))) (leaf 31981507 27 [5])) .nil) (row 33548287 39 [37] (leaf 33292033 30 [23]) .nil))
private def B55 : Cache := (row 28703743 25 [11,23] (row 25161727 35 [] (leaf 25100287 35 [1]) (row 27551207 33 [8,10,18,20,24] (row 26274137 18 [] (leaf 26122883 20 [8,16]) (leaf 27354779 19 [8])) (row 27620051 31 [2] .nil (row 28008961 30 [1,13] .nil (row 28405961 24 [14] (leaf 28276229 19 []) (leaf 28480063 34 [])))))) B54)
private def B56 : Cache := (row 38272951 24 [5,7,15,21] (row 36830951 31 [30] (row 36478903 25 [11] (row 36457879 21 [] (row 35638391 17 [] (leaf 34830451 22 [5]) (leaf 36119329 21 [1])) (leaf 36474523 23 [23])) .nil) (row 38268133 32 [] (row 37650043 24 [] (leaf 37356287 27 [2,4,18]) (row 37748651 28 [2,14] (leaf 37703173 22 [15]) .nil)) .nil)) (row 38273023 34 [19,23] .nil (row 42006127 34 [] (row 41682343 24 [11] (row 41435131 22 [1] (leaf 41083043 17 [14]) .nil) (leaf 41973247 30 [29])) .nil)))
private def B57 : Cache := (row 49930303 35 [] (row 47964541 30 [13,21] (row 46448599 25 [] (row 43005829 28 [1,3] (leaf 42940427 24 [6]) .nil) (row 47589821 28 [2] .nil (row 47595917 24 [6,12,16] .nil (leaf 47962531 24 [23])))) (row 49217527 29 [1] (row 47972291 24 [6] (leaf 47970751 26 [9,21,23]) (leaf 47972343 13 [2,3])) (leaf 49929287 26 [6,22]))) (row 49938431 29 [] (leaf 49938051 12 [6]) (leaf 50200193 27 [2,8])))
private def B58 : Cache := (row 50200543 38 [] B57 (leaf 50200573 36 []))
private def B59 : Cache := (row 42010343 23 [8,12,14] B56 B58)
private def B60 : Cache := (row 33554167 35 [5] B55 B59)
private def B61 : Cache := (row 24966167 29 [4,10] B53 B60)
private def B62 : Cache := (row 7995331 36 [5,23,35] B42 B61)
private def B63 : Cache := (row 61626541 23 [15] (row 57394049 27 [16] (row 57259649 20 [] (row 56960951 21 [6] (leaf 56958991 26 [1,13,15]) .nil) (leaf 57260023 24 [19])) (row 61254373 26 [19,23] (leaf 57409463 21 [2,8,12]) .nil)) (row 63455677 26 [17] (row 63015933 30 [2] (row 62386019 32 [] .nil (leaf 62523551 23 [])) .nil) (leaf 63463297 28 [21])))
private def B64 : Cache := (row 56951753 22 [2,4] (row 54814951 22 [1] (row 52657091 29 [6,26] (leaf 50331549 29 [1,16,24,25]) (row 54814597 24 [13,17] (row 54594583 27 [] (leaf 52657149 14 [3]) (leaf 54712547 26 [8])) .nil)) (row 55239823 24 [3] (leaf 54815231 26 [6]) (row 55245823 31 [7,15,23] .nil (row 55246783 23 [] .nil (leaf 56017921 20 [1,7]))))) B63)
private def B65 : Cache := (row 63463423 32 [3,15,31] B64 (row 66576067 39 [5] (row 63962953 27 [3] (row 63831577 29 [5] .nil (row 63926143 24 [7] .nil (leaf 63932689 17 [9]))) (row 64435793 17 [12] (leaf 63963007 29 [1,5,21,29]) (leaf 66572383 33 []))) (leaf 66584449 29 [23])))
private def B66 : Cache := (row 75485181 18 [] (row 73653191 26 [18] (row 72380221 25 [] (leaf 71839021 21 [3,15]) (row 72807961 21 [] (leaf 72387841 17 [5]) (leaf 72808447 28 [5,21]))) (row 75300861 15 [3,9] .nil (leaf 75401743 20 [3]))) (row 76545829 25 [3,15,19] (row 76528513 21 [3,19] (row 75938761 29 [9,25] (leaf 75497467 27 []) .nil) (leaf 76536631 27 [9])) (row 82828841 18 [14] (row 78783641 24 [10,14] .nil (leaf 82008599 19 [8,16])) (row 83289541 17 [9,11] (leaf 82869991 17 [17]) (leaf 83945839 21 [7])))))
private def B67 : Cache := (row 98435053 23 [] (row 95929027 27 [1,9,17,21] (row 95694787 28 [1] (row 94979617 18 [9] .nil (leaf 95191961 28 [18,26])) .nil) (row 95944691 27 [] (row 95932987 37 [5] (leaf 95932443 14 [2]) .nil) (leaf 95944701 14 [5]))) (row 99876737 27 [] (row 99745031 22 [22] (leaf 99615751 27 [3,21,23]) (leaf 99856417 22 [])) (row 100388513 21 [2,14] (leaf 100382767 29 [21]) (leaf 100644861 21 [6]))))
private def B68 : Cache := (row 92896711 21 [13] B66 B67)
private def B69 : Cache := (row 67108351 35 [3,15] B65 B68)
private def B70 : Cache := (row 107404441 28 [3] (row 100663097 32 [8,12] (row 100650623 29 [4,6,18,28] .nil (leaf 100662501 12 [1,3])) (row 105314023 24 [11,19] (row 105310651 23 [7] (leaf 105297163 27 []) .nil) (row 106565827 25 [5,9,17] .nil (leaf 106627189 21 [])))) (row 109630463 23 [4,6] (row 109630271 22 [10] (row 109151863 25 [19] .nil (leaf 109388423 19 [])) (leaf 109630337 23 [8])) (row 110480203 29 [7] (row 110472017 23 [18] (leaf 110394511 27 [1]) .nil) (leaf 113100313 17 [15]))))
private def B71 : Cache := (row 114800311 28 [1,17,19,27] (row 114519991 28 [3,19] (leaf 113909729 21 [16]) .nil) (row 127789741 22 [21] (row 126011359 30 [17] (row 114819069 15 [13] (leaf 114804399 14 [8]) .nil) (row 126018381 18 [1,2,7,18] .nil (row 127648057 17 [] (leaf 127640353 22 [19]) .nil))) (row 133152769 26 [5,11,23,25] (row 127860223 29 [7,19] (leaf 127836937 17 []) (leaf 127926013 22 [7])) .nil)))
private def B72 : Cache := (row 113771783 27 [] B70 B71)
private def B73 : Cache := (row 189894337 25 [5,9] (row 160148363 26 [8,14] (row 153047683 31 [] .nil (row 153064063 34 [3,7,11,15] .nil (row 153073189 21 [5] .nil (leaf 158914211 20 [])))) (row 167891869 17 [] (row 165296671 26 [19,23] (leaf 160165223 17 [16]) (row 165307013 25 [6,8] .nil (leaf 165627793 23 []))) (row 168021983 25 [14,22] .nil (leaf 172077953 23 [4,8,16,20])))) (row 191889371 28 [] (row 191389573 26 [] (row 191389313 26 [8,18] (leaf 190042247 29 [18,20]) .nil) (row 191864947 23 [] (leaf 191858053 29 []) (leaf 191888887 26 [5,25]))) (row 199233409 34 [] (leaf 197130737 27 []) .nil)))
private def B74 : Cache := (row 151895047 24 [] (row 147324647 28 [2,10,26,28] (row 147306101 30 [6] (row 140418791 27 [6,10,18] (leaf 140401931 29 [10]) (row 145591969 24 [7,17] .nil (leaf 145816201 19 [3,9,13,19]))) .nil) (row 150601719 20 [3,4,13,15] (row 150601629 14 [3,8] (leaf 150577183 24 []) .nil) (row 151887871 31 [1,19] (row 151869331 27 [] (leaf 150994603 37 []) .nil) .nil))) B73)
private def B75 : Cache := (row 133168771 32 [11] B72 B74)
private def B76 : Cache := (row 100646911 31 [7,31] B69 B75)
private def B77 : Cache := (row 200777791 28 [3,21] (row 199721089 30 [5] .nil (row 200776643 28 [14] (row 199728201 18 [1,13] .nil (leaf 199753347 8 [2])) .nil)) (row 201325053 10 [2] (row 200801921 28 [14,18] (leaf 200800771 27 [5,9,13,27]) (leaf 201325001 27 [2])) (row 219225241 23 [] (row 201326143 26 [] .nil (leaf 218689553 20 [2,12])) (row 220930547 24 [4,10,12] (leaf 219260647 20 [5]) (leaf 220942151 17 [])))))
private def B78 : Cache := (row 250062467 24 [24] (row 229600621 25 [1,5,15] (row 227806939 30 [5,19,25,29] (leaf 225939251 22 []) .nil) (row 229608871 20 [1,13] .nil (leaf 229636607 24 [6,8,14]))) (row 252063731 29 [18] (row 252036487 20 [1] (leaf 250094423 22 [14,16,18]) (leaf 252036761 28 [2])) (row 255295627 20 [1] (leaf 253790833 24 []) (leaf 255311743 25 [7]))))
private def B79 : Cache := (row 255327769 27 [5,23,27] B78 (row 255852511 31 [1,25] (row 255813121 25 [5] (leaf 255721471 26 [1]) (row 255850591 28 [1,5,17,21] (leaf 255850531 20 [7]) .nil)) (leaf 266305411 27 [1,17,19])))
private def B80 : Cache := (row 220987111 23 [] B77 B79)
private def B81 : Cache := (row 383766527 25 [] (row 328667419 19 [] (leaf 306181783 30 []) (row 341390701 17 [] (leaf 333423641 28 []) (row 341729441 22 [] .nil (leaf 382991897 17 [8,16])))) (row 398932181 22 [] (row 393739537 22 [] (leaf 383777657 21 [2]) (leaf 398418431 18 [])) (row 398982407 27 [2,12,14] .nil (leaf 399434297 25 [2,20]))))
private def B82 : Cache := (row 399450497 20 [4,18] B81 (row 401603459 25 [16,24] (row 399458671 26 [1,17] (leaf 399456529 28 [7,13,17]) (row 401555201 24 [6,10,14] (row 399506313 12 [3,4,10] .nil (leaf 399506567 22 [10,18])) .nil)) (row 402651967 26 [9,21] (row 402650111 22 [10] (leaf 402603647 21 [12,18,20]) .nil) (leaf 420159911 23 [18]))))
private def B83 : Cache := (row 306151423 31 [] (row 294649013 28 [2] (row 292312217 27 [] (leaf 291791233 23 []) (leaf 294613607 26 [])) (row 303775741 28 [3,7,11,17] (row 299581697 31 [4,12,24] .nil (row 301203073 22 [7] (leaf 301141793 21 []) (leaf 301940733 14 [4,10]))) (leaf 303792127 30 []))) B82)
private def B84 : Cache := (row 291680353 25 [] B80 B83)
private def B85 : Cache := (row 504073523 23 [10,16,22] (row 455639297 17 [8,10] (row 454452863 20 [] (row 441918303 12 [7] .nil (leaf 451934963 21 [8])) (row 455638789 22 [11] (leaf 455630081 25 []) .nil)) (row 459201241 25 [] .nil (leaf 495876529 19 [1,17]))) (row 510655051 24 [5,9,15] (row 507707383 31 [7] .nil (leaf 510593689 19 [])) (row 511595011 21 [] (leaf 511442941 26 []) (leaf 511701181 25 [25]))))
private def B86 : Cache := (row 441902567 28 [8,22] (row 440823527 26 [8] (row 437595281 17 [2] (row 434284283 23 [2,4,6,16,20] (leaf 429619711 21 [3]) .nil) (leaf 438521221 31 [7,13,19,29])) .nil) B85)
private def B87 : Cache := (row 589298587 33 [21] (row 588774301 23 [19,21] (row 583663543 22 [] (leaf 579053971 25 [1,9]) (row 584588747 21 [2] .nil (leaf 586005767 17 [2]))) (leaf 589226933 22 [])) (row 602302721 22 [] (row 598473991 17 [13,15] (row 597603199 26 [] .nil (leaf 597700591 28 [11,27])) (row 602280227 27 [2] (leaf 599163267 8 []) .nil)) (leaf 602308481 26 [])))
private def B88 : Cache := (row 575574101 21 [6] (row 536866807 35 [17] (row 532672417 27 [] (leaf 532610821 26 [5,13,17]) .nil) (row 574248841 22 [1,5,7,9,13,21] (leaf 571077791 26 [2]) .nil)) B87)
private def B89 : Cache := (row 511705021 26 [1,9] B86 B88)
private def B90 : Cache := (row 666882407 17 [10] (row 612366631 27 [] (row 607551103 32 [7,31] (leaf 602406887 26 [18,20]) (row 607551487 24 [] .nil (leaf 607576063 23 [3]))) (row 661649029 18 [1,5] (row 656069527 17 [] .nil (leaf 656484463 23 [11])) (leaf 662853991 17 [9,15]))) (row 672169951 29 [7] (leaf 672098047 29 [13,29]) (leaf 683420963 20 [2])))
private def B91 : Cache := (row 798917341 26 [1] (row 767532991 24 [1,7] (row 765534271 28 [7,11,19] (row 688801793 26 [16] .nil (leaf 756110023 21 [])) (row 767376901 18 [5] (leaf 765859609 17 [5]) .nil)) (row 796788221 24 [22] (row 767557631 22 [2,10] .nil (leaf 787478323 20 [3])) (leaf 797964053 18 [10,14]))) (row 803110019 23 [] (row 799014911 26 [10,22] (leaf 799012499 21 []) (leaf 803102977 20 [17])) (row 805169153 21 [2] .nil (leaf 805300211 30 []))))
private def B92 : Cache := (row 688162309 17 [9,13] B90 B91)
private def B93 : Cache := (row 883836887 20 [10] (row 876900683 22 [2,8] (leaf 875106623 24 [2,6,8]) (row 877025447 20 [] .nil (row 881539993 21 [] (leaf 877043711 27 [14]) (leaf 883576181 17 [10])))) (row 883949567 28 [2] (leaf 883947601 21 [3,15,19]) (row 911376383 21 [2,4] (row 903232783 18 [11] .nil (leaf 910013693 27 [2,4])) (leaf 916053121 31 [11]))))
private def B94 : Cache := (row 1022883937 29 [21] (row 1008147043 25 [] (row 1008131617 22 [13,17,21] (row 1000377619 22 [] (leaf 918396929 24 [4]) (leaf 1005521689 18 [])) (row 1008145667 21 [8] .nil (leaf 1008146791 17 []))) (row 1015414657 25 [5,25] (leaf 1015407037 23 []) (leaf 1021186891 25 [3]))) (row 1023408223 23 [3] (row 1023408163 28 [] (leaf 1023279391 26 [7,13,17]) .nil) (leaf 1023410041 29 [5,7,9])))
private def B95 : Cache := (row 916159927 27 [9] B93 B94)
private def B96 : Cache := (row 805304831 25 [6,18] B92 B95)
private def B97 : Cache := (row 602406527 26 [22] B89 B96)
private def B98 : Cache := (row 421212497 24 [6,8] B84 B97)
private def B99 : Cache := (row 199466471 17 [10,14] B76 B98)
private def B100 : Cache := (row 1204813751 27 [] (row 1178590151 21 [] (row 1073733343 29 [15] .nil (row 1158107941 25 [3,15] (row 1148270177 17 [2,6,12] (leaf 1140252721 17 []) .nil) (row 1167327013 18 [] .nil (leaf 1177398913 17 [])))) (row 1195206269 21 [12,20] (leaf 1178596051 28 [7,19]) (row 1198326407 19 [] (leaf 1195376321 19 [2,10]) (leaf 1204813031 22 [])))) (row 1224734359 29 [] (row 1224579073 30 [3] (row 1206496933 17 [] .nil (leaf 1215159241 22 [9])) (leaf 1224596353 24 [])) (row 1281323971 29 [] (leaf 1281323959 21 []) (row 1322255897 20 [2,18] (leaf 1315493351 22 [18]) .nil))))
private def B101 : Cache := (row 1523042177 21 [4,12,14] (row 1344339967 25 [1,25] (row 1322372993 22 [2,8,18,20] .nil (row 1333694437 25 [] .nil (leaf 1342897999 29 [3,13,19]))) (row 1519042171 17 [7,11,17] (leaf 1374072631 22 []) .nil)) (row 1535066111 19 [] (row 1534865347 22 [5] (leaf 1531117507 22 [5]) (leaf 1534865407 25 [17,25])) (row 1597834681 23 [1,3,19] (row 1597826561 20 [] (leaf 1596976679 21 []) .nil) .nil)))
private def B102 : Cache := (row 1766037661 21 [1,21] (row 1610416127 26 [2,16] (row 1606405793 23 [8,20] (leaf 1606222327 29 [17,29]) (row 1610407423 24 [7] .nil (leaf 1610409967 25 []))) (row 1733689319 24 [] (row 1610600421 14 [7] .nil (leaf 1684823111 20 [10])) (row 1754087407 25 [9] (leaf 1750705783 19 []) (leaf 1762972363 19 [7])))) (row 1806691279 21 [5] (row 1767893797 24 [21] (leaf 1767754577 21 [2]) (leaf 1793016289 23 [1,5,11,19])) (row 1832320951 21 [1,21] (row 1821556663 24 [] .nil (leaf 1822530137 18 [16])) .nil)))
private def B103 : Cache := (row 1606107907 23 [5,9,13] B101 B102)
private def B104 : Cache := (row 1322359889 21 [] B100 B103)
private def B105 : Cache := (row 2147483647 38 [] (row 2130702241 37 [21,31] (row 2042609977 24 [1] (row 2030829187 29 [1] (row 2016346961 18 [14] (leaf 2016263723 24 [6]) (leaf 2016509853 11 [10])) .nil) (row 2046820351 27 [13] (leaf 2046816223 24 [11]) (leaf 2130434143 24 []))) (row 2147477503 28 [15] (row 2147205121 22 [7] (leaf 2147074051 19 [1]) .nil) .nil)) (row 2246704871 22 [6] (row 2229152641 25 [3,21] .nil (leaf 2246688011 25 [10,22])) (row 2316249979 17 [1] (leaf 2302567937 20 []) (leaf 2333293321 17 [15]))))
private def B106 : Cache := (row 1836806071 21 [] B104 B105)
private def B107 : Cache := (row 2430205951 22 [1] (row 2409627503 29 [6,16,18] (row 2356911103 24 [] (leaf 2334654403 23 [3,15,23]) (row 2409112837 17 [13] (leaf 2397044609 22 [4]) (leaf 2409620371 19 []))) (row 2415524351 21 [] (leaf 2412989263 17 [15]) (leaf 2430031081 19 [1]))) (row 2521073141 17 [] (row 2449008643 20 [] (row 2430318409 24 [23] .nil (leaf 2448903073 24 [])) (row 2449024951 24 [1] .nil (leaf 2449454191 24 [1,13,19]))) (row 2667674497 37 [17,21] (leaf 2630702611 24 [15,19]) .nil)))
private def B108 : Cache := (row 2688659423 19 [] B107 (row 3062233123 22 [] (row 3062105857 22 [] (row 2688679933 26 [] .nil (leaf 3045748417 21 [5])) (leaf 3062232703 26 [3,15])) (row 3187736449 28 [] (row 3062234953 23 [19] (leaf 3062234753 19 [2,12]) (row 3069724673 22 [2] .nil (leaf 3069749261 17 []))) (row 3191865343 28 [] (leaf 3191840231 25 [2]) .nil))))
private def B109 : Cache := (row 3507746477 18 [14] (row 3221219327 26 [2,6,26] (row 3220289603 27 [8,14,16,20] (leaf 3195669361 24 [5,7,9,15,23]) (leaf 3220695041 17 [])) (row 3499003289 26 [] (leaf 3369918593 17 [14]) (leaf 3501411493 21 [3]))) (row 3613850503 24 [11] (row 3535536127 27 [5,17] (leaf 3508156583 18 [8]) (leaf 3535798267 25 [5,25])) (row 3644912119 20 [3] (leaf 3635815553 18 [12,14]) (leaf 3645505463 20 [2]))))
private def B110 : Cache := (row 3664639639 28 [1,25] B109 (row 4061659009 25 [] (row 3673438213 17 [] (leaf 3664641829 26 [3,13,15]) (row 4032527311 18 [] (row 4029255353 17 [] (leaf 4022086373 17 [2]) .nil) (row 4061140087 22 [9] (leaf 4032873503 18 [14]) .nil))) (row 4093478401 29 [1,9,25] (row 4090766377 17 [5,17] (leaf 4084475713 23 []) .nil) (leaf 4093609411 19 [1,19]))))
private def B111 : Cache := (row 3195539329 24 [] B108 B110)
private def B112 : Cache := (row 5334778129 22 [] (row 4898413441 23 [17,21] (row 4860673921 23 [9,11] (row 4826001541 21 [5,15] (leaf 4780728943 23 [11]) .nil) .nil) (row 4898909623 19 [] .nil (row 5289239677 19 [5,17] .nil (leaf 5293187629 22 [21])))) (row 6124469123 20 [] (row 5464077761 19 [] (leaf 5376682943 19 []) (row 5496776801 17 [6,10] .nil (leaf 6048544951 18 [11]))) (row 6375468961 24 [1] (row 6139123751 21 [6] .nil (leaf 6139506713 17 [6])) .nil)))
private def B113 : Cache := (row 4714388423 26 [2,12,14] (row 4294434817 21 [] (row 4261412863 32 [] (leaf 4261379209 27 [1,11,27]) .nil) (row 4493409461 25 [] .nil (row 4677558271 27 [] (leaf 4669128193 17 [3]) .nil))) B112)
private def B114 : Cache := (row 6442450941 16 [5,9] (row 6441271103 23 [10] (row 6425661089 26 [] (row 6391939457 17 [8] (leaf 6391074847 22 [13]) .nil) (leaf 6440329381 17 [13])) (row 6441656321 21 [] (leaf 6441639871 30 [1,25]) (row 6442432509 12 [9] (leaf 6442431487 25 [1]) .nil))) (row 7053180647 23 [16] (row 6740097191 25 [6] (leaf 6739018151 21 [2,10]) (leaf 7011745511 21 [])) .nil))
private def B115 : Cache := (row 7347224503 25 [3,23] (row 7238710021 21 [5] (row 7226728933 23 [3] (leaf 7071058769 26 []) (leaf 7228882561 20 [])) (row 7329279277 22 [1,5] (leaf 7290812801 17 [2]) (leaf 7347219871 22 [1]))) (row 8170488121 21 [5,11,15] (row 8065054819 22 [3,9] (row 8045034113 22 [8] (leaf 7348406081 19 [18]) .nil) (row 8065167233 23 [] .nil (leaf 8168935843 17 []))) (row 8185988641 17 [5] (leaf 8181517147 17 []) (leaf 8522760577 22 []))))
private def B116 : Cache := (row 7070445287 23 [] B114 B115)
private def B117 : Cache := (row 6375472771 25 [25] B113 B116)
private def B118 : Cache := (row 4260632449 24 [] B111 B117)
private def B119 : Cache := (row 2334654391 24 [7,11,13] B106 B118)
private def B120 : Cache := (row 12782367137 27 [2,4,8] (row 12278249033 27 [10,20] (row 12248940161 21 [] (row 12152028697 20 [9] .nil (leaf 12184175483 17 [])) (leaf 12253761049 19 [])) (row 12767436263 25 [8] .nil (leaf 12782157697 19 [13]))) (row 12849770497 23 [] (row 12848993921 19 [] (leaf 12784238589 14 [8]) .nil) (row 12851118337 20 [] .nil (row 12851245961 27 [] .nil (leaf 12880634191 17 [15])))))
private def B121 : Cache := (row 10754719463 25 [4,16,24] (row 9427068647 20 [8,10,20] (row 8986820327 29 [12,18,24] (leaf 8588861443 21 []) (leaf 9355061273 18 [])) (row 9637035137 20 [4] (row 9636935681 35 [6,22] (leaf 9428720927 27 [6]) (leaf 9636941441 18 [])) (row 9796817539 24 [5,21] (leaf 9651998479 21 [11,21]) .nil))) B120)
private def B122 : Cache := (row 16374007297 21 [21] (row 16366174207 35 [1] (row 14696288897 21 [16] (row 14694438851 22 [22] .nil (leaf 14694439741 23 [15])) (row 16338015769 20 [9,17] (leaf 16088346641 20 [6,10]) .nil)) (leaf 16371946051 17 [1,13])) (row 18710230169 20 [] (row 18375938341 17 [3,15] (row 17176674313 21 [11] (leaf 16374560767 26 [9,25]) .nil) (row 18706839623 21 [4] (leaf 18638962201 17 [3]) .nil)) (row 18857446631 18 [] (leaf 18840776509 28 [1,3,21]) (leaf 19126419073 17 []))))
private def B123 : Cache := (row 14692561187 17 [2] (row 14106352583 26 [2,22] (row 12882804607 27 [5] (row 12882796543 25 [11] (leaf 12882526211 17 []) .nil) (row 14032699111 20 [] (row 14030415143 21 [4,14] (leaf 13478036021 22 []) .nil) .nil)) (row 14138887541 20 [] (leaf 14106361013 20 []) (row 14658320641 17 [5] (leaf 14656990081 19 [1,11]) (leaf 14658567809 18 [12])))) B122)
private def B124 : Cache := (row 12881223937 21 [] B121 B123)
private def B125 : Cache := (row 25561186813 24 [] (row 24561026561 19 [] (row 19591271299 17 [7] (row 19306229413 20 [15] (leaf 19276460129 22 []) (row 19439266177 17 [1] (leaf 19321840001 17 []) .nil)) (row 19595507713 20 [] .nil (leaf 24325505023 25 []))) (row 25501843967 19 [4,10,12] (leaf 25497222689 17 [4]) .nil)) (row 25769730047 20 [2,20] (row 25699197217 17 [1,17] (row 25697972227 18 [] (leaf 25564823617 17 []) .nil) (row 25702498433 19 [2,4] .nil (leaf 25765406753 17 []))) (row 28280828161 18 [1,3,13] (row 28061964641 17 [6] (leaf 25769752831 23 [5,21]) .nil) (row 28282892293 25 [11] (leaf 28281781991 19 []) (leaf 28518145759 22 [11])))))
private def B126 : Cache := (row 37676621473 17 [] (row 34355273761 23 [] (row 32675883619 17 [] (leaf 32180117471 17 [14]) (row 32971840129 17 [5] (row 32747983363 26 [] (leaf 32726209051 17 [3]) .nil) (leaf 34355150881 17 []))) (row 36745172237 18 [] .nil (row 37062638959 25 [5,13] .nil (leaf 37674726301 19 [])))) (row 39191276911 20 [17] (row 39186380833 17 [7] (row 38546491721 17 [] .nil (leaf 38881230721 19 [5])) (leaf 39187073953 17 [3,7,15])) (row 43353655621 17 [] (row 41002367011 23 [15,17] .nil (row 43018796851 20 [] (leaf 43006398923 22 [2]) .nil)) (row 51398296387 17 [] (leaf 48994162177 25 [9,13,25]) .nil))))
private def B127 : Cache := (row 28907086309 17 [] B125 B126)
private def B128 : Cache := (row 68182084489 28 [25] (row 65488065283 17 [11] (row 53918666257 25 [5] (leaf 51539607551 24 []) (row 56558203651 20 [5] (leaf 53920913251 17 []) (leaf 58778007683 19 []))) (row 65489756221 23 [11] .nil (leaf 65944418629 17 []))) (row 77107200257 18 [2] (row 74118877057 17 [5] (row 68706353251 18 [] .nil (leaf 68718952447 24 [])) (row 74700938113 20 [] .nil (leaf 75353099203 17 []))) (row 77757089281 17 [] (leaf 77225373349 17 [3]) .nil)))
private def B129 : Cache := (row 102273189377 18 [4,10,12] (row 86037753727 25 [] (row 86018040421 17 [15] (row 78382479361 17 [] .nil (leaf 85365583777 22 [21])) (row 86028549863 18 [8] .nil (leaf 86037081023 17 [6]))) (row 97474668097 19 [1] (row 87257172449 17 [8] .nil (leaf 87941001569 17 [])) (row 98231367683 17 [] (leaf 97991511713 17 [12]) (leaf 102260314691 17 [6])))) (row 112047802241 17 [] (row 107830368001 17 [1,9,13] (row 103062235169 32 [] (leaf 102809436931 22 [3,9,11,13,21]) .nil) .nil) (row 115627827841 18 [] (row 112247850373 17 [11] .nil (leaf 112261595009 20 [8])) (row 117255995009 18 [] .nil (leaf 117573793793 17 [])))))
private def B130 : Cache := (row 78372612163 21 [19] B128 B129)
private def B131 : Cache := (row 51404767489 18 [1,11] B127 B130)
private def B132 : Cache := (row 19274033507 17 [] B124 B131)
private def B133 : Cache := (row 137421389857 17 [1] (row 130991277601 17 [] (row 130979762047 22 [1] (leaf 130979749921 17 [3,15]) (leaf 130980487171 23 [3])) (row 130996502467 17 [17] (leaf 130996485247 21 [1,5,9,21]) .nil)) (row 150859572767 25 [] (row 143771569153 17 [] (leaf 137421905953 17 []) (row 149401866883 20 [3,7] (leaf 146982579841 17 [1]) (leaf 150726212071 31 [5]))) (row 154422765061 17 [5] (leaf 154191063041 17 []) (leaf 156749220769 21 [13,19]))))
private def B134 : Cache := (row 206099705857 22 [] (row 196487563277 17 [2] (row 172054502401 18 [3,7] (row 169272949009 17 [7] .nil (leaf 169276335247 18 [])) (row 196462766081 17 [10] (leaf 194437299841 17 []) (leaf 196464258311 17 [14]))) (row 205596450817 22 [13] (leaf 205594067971 17 [3,17]) (row 205621428223 30 [23] (leaf 205619987081 17 []) .nil))) (row 234511981441 18 [5,9,17] (row 206158430111 21 [] (leaf 206132215841 17 [2,10]) (leaf 224523189991 17 [15])) (row 261944983561 19 [1,19] (row 235111180289 17 [] .nil (leaf 259946184577 17 [])) (leaf 261959000131 17 [5,9,15]))))
private def B135 : Cache := (row 156766306231 29 [1] B133 B134)
private def B136 : Cache := (row 274827034723 23 [] (row 272730423169 26 [25] (row 261991981057 17 [9] .nil (leaf 272729642881 17 [7])) .nil) (row 308381935649 19 [12] (row 296475601921 17 [] (row 274842779647 21 [] (leaf 274842517603 22 [19]) .nil) (row 301719069383 20 [] (row 298803780481 17 [9,11] (leaf 296479847809 17 [1]) .nil) (leaf 305969684221 17 [1,15]))) (row 313441645441 22 [7] (leaf 308382119939 17 []) .nil)))
private def B137 : Cache := (row 411192647713 21 [] (row 338524033537 17 [] (row 313494331393 20 [19] .nil (row 327973314661 17 [5,13] (leaf 313496582281 20 [13]) .nil)) (row 409045688321 17 [] (row 338548741381 17 [17] .nil (leaf 392928360467 17 [2])) (leaf 411167801347 19 [9]))) (row 412315549697 20 [] (row 411192893443 23 [] .nil (row 412246600193 17 [8] (leaf 412241362943 26 [8,14]) .nil)) (row 462455072899 17 [13] (leaf 448989263641 17 [7]) (row 469023953539 17 [] (leaf 466611869761 17 []) .nil))))
private def B138 : Cache := (row 313491794179 17 [17] B136 B137)
private def B139 : Cache := (row 261961015297 25 [] B135 B138)
private def B140 : Cache := (row 603441178343 17 [] (row 523968202273 17 [] (row 516184672513 17 [3,11] (row 516142505951 17 [] (leaf 514882187231 17 [2]) .nil) (row 523890049027 17 [] (leaf 516222347269 21 [1]) .nil)) (row 549684503041 18 [7] (leaf 549650809627 17 []) (leaf 575156518631 17 [6]))) (row 656037883871 17 [6,14] (row 603442904807 21 [] .nil (row 626950389763 17 [11] (leaf 616846687361 17 []) (leaf 626993323393 17 []))) (row 783907063297 17 [17] (leaf 688102366387 19 []) (row 818041438211 17 [] (leaf 817117528063 27 []) .nil))))
private def B141 : Cache := (row 1099373740291 17 [13] (row 824633720831 28 [] (row 822486236801 21 [] (row 822335586313 19 [19] .nil (leaf 822483883649 17 [])) .nil) (row 1029764353949 17 [] (row 1029643609957 17 [] (leaf 937876192081 17 []) (leaf 1029763738559 20 [16])) (row 1047746551297 17 [] .nil (leaf 1047930189577 17 [])))) (row 1567813158433 17 [] (row 1224071987521 17 [] (row 1194730717111 26 [1,13] .nil (leaf 1197457014503 17 [])) (row 1244262549889 18 [] .nil (leaf 1376593604063 17 [2,8,10]))) (row 1632121126529 17 [8] (row 1567814095363 17 [7] .nil (leaf 1567848104707 17 [17])) (row 1636345339969 17 [17] (leaf 1636115160961 18 []) .nil))))
private def B142 : Cache := (row 822335094883 17 [] B140 B141)
private def B143 : Cache := (row 4397476016137 21 [17] (row 2467031847169 17 [] (row 1810190520577 17 [9] (leaf 1649061658883 17 [16]) (row 2351766225217 17 [5] (leaf 2064654020621 17 []) (leaf 2411624135581 21 []))) (row 3289308895489 17 [1] (row 2792384736961 17 [17] .nil (leaf 3143431622657 17 [2])) (row 3297972795401 17 [] .nil (leaf 3700090270369 17 [15,17])))) (row 8794949812513 17 [] (row 5015946577801 19 [3,17] (row 4946983912967 17 [] (leaf 4934311862657 17 []) (leaf 5015066460163 17 [11])) (row 8383758598147 17 [9] (leaf 5162380332001 17 [5]) .nil)) (row 13159754170369 17 [1,15] (row 11012748811991 17 [] (leaf 9868629434441 17 []) .nil) (row 13191966363649 17 [] (leaf 13191954300929 17 []) .nil))))
private def B144 : Cache := (row 39814380379009 17 [] (row 35177929621507 23 [] (row 30017228570881 17 [17] .nil (leaf 35177828976643 17 [7])) (leaf 35179957592419 17 [1,7,17])) (row 78945772503811 17 [5] (row 67068061779457 17 [] (leaf 52638179825929 17 []) (row 69806204108803 17 [] .nil (leaf 75245211654397 17 [13]))) (row 562845750335521 17 [13] (leaf 156658066728439 17 [11]) (row 562944400171561 17 [] .nil (leaf 36028726135226401 17 [1,11])))))
private def B145 : Cache := (row 26319507816451 17 [] (row 17590038552577 18 [] (row 17588930746369 17 [3,13,15] (row 16767519817729 17 [7,13] (leaf 15045278527561 17 [9]) .nil) .nil) (row 20063939713921 17 [3] (row 19123154116681 17 [] (leaf 17592013553929 17 [9]) (leaf 20063882310529 17 [5,17])) (leaf 26319492087841 17 [11,17]))) B144)
private def B146 : Cache := (row 13191992043521 17 [] B143 B145)
private def B147 : Cache := (row 1644952461601 18 [] B142 B146)
private def B148 : Cache := (row 512128162277 21 [] B139 B147)
private def B149 : Cache := (row 129035625473 22 [18] B132 B148)
private def B150 : Cache := (row 8588345347 23 [] B119 B149)
private def B151 : Cache := (row 1073602561 29 [1,21,29] B99 B150)
private def B152 : Cache := (row 50317313 26 [] B62 B151)
private def B153 : Cache := (row 1048573 41 [11,23] B27 B152)
def table : Cache := B153
def cached (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  let fallback := fun _ : Unit=>scan (lo-1) hi (fun p=>ok p && !excludesComposite p) 128 (2*d)
  if hi+1 < 2*d then [] else
  match lookup d table with
  | some (H,ps) => if hi≤H then ps.filter (fun p=>lo-1 < p && p ≤ hi && ok p) else fallback ()
  | none => fallback ()

def choicesRow (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let all := (Core243Event.products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>cached present s lo hi (3^j*d)))
  all.insertionSort (·≤·)

def validate : Cache → Bool
 | .nil => true
 | .node d hi ps l r =>
   (0 < d && ps==scan 0 hi (fun p => !excludesComposite p) 128 (2*d)) && validate l && validate r

theorem lookup_sound (d : Nat) (t : Cache) (yes : validate t=true) {hi ps} :
    lookup d t=some (hi,ps) → 0 < d ∧ ps=scan 0 hi (fun p=> !excludesComposite p) 128 (2*d) := by
  induction t with
  | nil => simp [lookup]
  | node v H qs l r il ir =>
    simp only [validate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
    unfold lookup
    split <;> rename_i h
    · exact il yes.1.2
    · split <;> rename_i h2
      · exact ir yes.2
      · have eq : v=d := by omega
        rintro e
        cases e
        simpa [←eq] using yes.1.1

theorem scan_filter {lo hi H : Nat} (le : hi  ≤  H) (ok : Nat → Bool) (k z : Nat)
    (pos : 2  ≤  z) :
    scan lo hi (fun p=>ok p && !excludesComposite p) k z =
     (scan 0 H (fun p=> !excludesComposite p) k z).filter (fun p=>lo < p && p  ≤  hi && ok p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have pos' : 2 ≤ 2*z := by omega
    have posp : 0 < z-1 := by omega
    by_cases hz : z ≤ hi+1
    · have hzH : z ≤ H+1 := by omega
      have top : z-1 ≤ hi := by omega
      cases he : excludesComposite (z-1) <;> cases ho : ok (z-1) <;> by_cases hl : lo < z-1 <;>
        simp [scan,hz,hzH,posp,he,ho,hl,top,ih _ pos']
    · by_cases hzH : z ≤ H+1
      · have n : ¬z-1 ≤ hi := by omega
        have nz : ¬2*z ≤ hi+1 := by omega
        have stay : scan lo hi (fun p=>ok p && !excludesComposite p) k (2*z)=[] := by
          cases k <;> simp [scan,nz]
        cases he : excludesComposite (z-1) <;>
          simp [scan,hz,hzH,posp,he,n,←ih _ pos',stay]
      · simp [scan,hz,hzH]

theorem cached_eq (valid : validate table=true) (present : Bool) (s : Node) (lo hi d : Nat) :
    cached present s lo hi d=scan (lo-1) hi
      (fun p=>(!(excluded present).contains p && validShape s.parts p) && !excludesComposite p)
      128 (2*d) := by
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  by_cases outside : hi+1 < 2*d
  · unfold cached
    rw [if_pos outside]
    rw [scan,if_neg (by omega)]
  · unfold cached
    rw [if_neg outside]
    cases h : lookup d table with
    | none => rfl
    | some entry =>
      obtain ⟨H,ps⟩ := entry
      obtain ⟨pos,eq⟩ := lookup_sound d table valid h
      by_cases fit : hi ≤ H
      · simp only [fit,if_true,eq]
        exact (scan_filter (lo:=lo-1) fit ok 128 (2*d) (by omega)).symm
      · simp only [fit,if_false]

private theorem checked_row {d k : Nat} {es : List Nat} {l r : Cache}
    (ok : (0 < d && es.map (fun j => 2^j*d-1) ==
      scan 0 (2^(k+1)*d-2) (fun p => !excludesComposite p) 128 (2*d)) = true)
    (left : validate l = true) (right : validate r = true) : validate (row d k es l r) = true := by
  simp only [row, validate, ok, left, right, Bool.true_and]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v0 : validate B0=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v1 : validate B1=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v2 : validate B2=true := checked_row (by decide +kernel) v1 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v3 : validate B3=true := checked_row (by decide +kernel) v0 v2
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v4 : validate B4=true := checked_row (by decide +kernel) v3 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v5 : validate B5=true := checked_row (by decide +kernel) (by decide +kernel) v4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v6 : validate B6=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v7 : validate B7=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v8 : validate B8=true := checked_row (by decide +kernel) v6 v7
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v9 : validate B9=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v10 : validate B10=true := checked_row (by decide +kernel) (by decide +kernel) v9
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v11 : validate B11=true := checked_row (by decide +kernel) v10 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v12 : validate B12=true := checked_row (by decide +kernel) v11 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v13 : validate B13=true := checked_row (by decide +kernel) v8 v12
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v14 : validate B14=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v15 : validate B15=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v16 : validate B16=true := checked_row (by decide +kernel) v14 v15
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v17 : validate B17=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v18 : validate B18=true := checked_row (by decide +kernel) v17 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v19 : validate B19=true := checked_row (by decide +kernel) v16 v18
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v20 : validate B20=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v21 : validate B21=true := checked_row (by decide +kernel) v20 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v22 : validate B22=true := checked_row (by decide +kernel) (by decide +kernel) v21
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v23 : validate B23=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v24 : validate B24=true := checked_row (by decide +kernel) v22 v23
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v25 : validate B25=true := checked_row (by decide +kernel) v19 v24
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v26 : validate B26=true := checked_row (by decide +kernel) v13 v25
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v27 : validate B27=true := checked_row (by decide +kernel) v5 v26
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v28 : validate B28=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v29 : validate B29=true := checked_row (by decide +kernel) v28 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v30 : validate B30=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v31 : validate B31=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v32 : validate B32=true := checked_row (by decide +kernel) v30 v31
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v33 : validate B33=true := checked_row (by decide +kernel) v29 v32
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v34 : validate B34=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v35 : validate B35=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v36 : validate B36=true := checked_row (by decide +kernel) v34 v35
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v37 : validate B37=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v38 : validate B38=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v39 : validate B39=true := checked_row (by decide +kernel) (by decide +kernel) v38
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v40 : validate B40=true := checked_row (by decide +kernel) v37 v39
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v41 : validate B41=true := checked_row (by decide +kernel) v36 v40
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v42 : validate B42=true := checked_row (by decide +kernel) v33 v41
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v43 : validate B43=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v44 : validate B44=true := checked_row (by decide +kernel) (by decide +kernel) v43
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v45 : validate B45=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v46 : validate B46=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v47 : validate B47=true := checked_row (by decide +kernel) v45 v46
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v48 : validate B48=true := checked_row (by decide +kernel) v44 v47
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v49 : validate B49=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v50 : validate B50=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v51 : validate B51=true := checked_row (by decide +kernel) v49 v50
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v52 : validate B52=true := checked_row (by decide +kernel) (by decide +kernel) v51
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v53 : validate B53=true := checked_row (by decide +kernel) v48 v52
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v54 : validate B54=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v55 : validate B55=true := checked_row (by decide +kernel) (by decide +kernel) v54
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v56 : validate B56=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v57 : validate B57=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v58 : validate B58=true := checked_row (by decide +kernel) v57 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v59 : validate B59=true := checked_row (by decide +kernel) v56 v58
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v60 : validate B60=true := checked_row (by decide +kernel) v55 v59
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v61 : validate B61=true := checked_row (by decide +kernel) v53 v60
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v62 : validate B62=true := checked_row (by decide +kernel) v42 v61
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v63 : validate B63=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v64 : validate B64=true := checked_row (by decide +kernel) (by decide +kernel) v63
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v65 : validate B65=true := checked_row (by decide +kernel) v64 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v66 : validate B66=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v67 : validate B67=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v68 : validate B68=true := checked_row (by decide +kernel) v66 v67
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v69 : validate B69=true := checked_row (by decide +kernel) v65 v68
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v70 : validate B70=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v71 : validate B71=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v72 : validate B72=true := checked_row (by decide +kernel) v70 v71
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v73 : validate B73=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v74 : validate B74=true := checked_row (by decide +kernel) (by decide +kernel) v73
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v75 : validate B75=true := checked_row (by decide +kernel) v72 v74
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v76 : validate B76=true := checked_row (by decide +kernel) v69 v75
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v77 : validate B77=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v78 : validate B78=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v79 : validate B79=true := checked_row (by decide +kernel) v78 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v80 : validate B80=true := checked_row (by decide +kernel) v77 v79
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v81 : validate B81=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v82 : validate B82=true := checked_row (by decide +kernel) v81 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v83 : validate B83=true := checked_row (by decide +kernel) (by decide +kernel) v82
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v84 : validate B84=true := checked_row (by decide +kernel) v80 v83
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v85 : validate B85=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v86 : validate B86=true := checked_row (by decide +kernel) (by decide +kernel) v85
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v87 : validate B87=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v88 : validate B88=true := checked_row (by decide +kernel) (by decide +kernel) v87
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v89 : validate B89=true := checked_row (by decide +kernel) v86 v88
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v90 : validate B90=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v91 : validate B91=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v92 : validate B92=true := checked_row (by decide +kernel) v90 v91
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v93 : validate B93=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v94 : validate B94=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v95 : validate B95=true := checked_row (by decide +kernel) v93 v94
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v96 : validate B96=true := checked_row (by decide +kernel) v92 v95
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v97 : validate B97=true := checked_row (by decide +kernel) v89 v96
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v98 : validate B98=true := checked_row (by decide +kernel) v84 v97
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v99 : validate B99=true := checked_row (by decide +kernel) v76 v98
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v100 : validate B100=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v101 : validate B101=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v102 : validate B102=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v103 : validate B103=true := checked_row (by decide +kernel) v101 v102
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v104 : validate B104=true := checked_row (by decide +kernel) v100 v103
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v105 : validate B105=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v106 : validate B106=true := checked_row (by decide +kernel) v104 v105
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v107 : validate B107=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v108 : validate B108=true := checked_row (by decide +kernel) v107 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v109 : validate B109=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v110 : validate B110=true := checked_row (by decide +kernel) v109 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v111 : validate B111=true := checked_row (by decide +kernel) v108 v110
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v112 : validate B112=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v113 : validate B113=true := checked_row (by decide +kernel) (by decide +kernel) v112
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v114 : validate B114=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v115 : validate B115=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v116 : validate B116=true := checked_row (by decide +kernel) v114 v115
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v117 : validate B117=true := checked_row (by decide +kernel) v113 v116
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v118 : validate B118=true := checked_row (by decide +kernel) v111 v117
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v119 : validate B119=true := checked_row (by decide +kernel) v106 v118
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v120 : validate B120=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v121 : validate B121=true := checked_row (by decide +kernel) (by decide +kernel) v120
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v122 : validate B122=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v123 : validate B123=true := checked_row (by decide +kernel) (by decide +kernel) v122
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v124 : validate B124=true := checked_row (by decide +kernel) v121 v123
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v125 : validate B125=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v126 : validate B126=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v127 : validate B127=true := checked_row (by decide +kernel) v125 v126
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v128 : validate B128=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v129 : validate B129=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v130 : validate B130=true := checked_row (by decide +kernel) v128 v129
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v131 : validate B131=true := checked_row (by decide +kernel) v127 v130
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v132 : validate B132=true := checked_row (by decide +kernel) v124 v131
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v133 : validate B133=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v134 : validate B134=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v135 : validate B135=true := checked_row (by decide +kernel) v133 v134
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v136 : validate B136=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v137 : validate B137=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v138 : validate B138=true := checked_row (by decide +kernel) v136 v137
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v139 : validate B139=true := checked_row (by decide +kernel) v135 v138
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v140 : validate B140=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v141 : validate B141=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v142 : validate B142=true := checked_row (by decide +kernel) v140 v141
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v143 : validate B143=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v144 : validate B144=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v145 : validate B145=true := checked_row (by decide +kernel) (by decide +kernel) v144
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v146 : validate B146=true := checked_row (by decide +kernel) v143 v145
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v147 : validate B147=true := checked_row (by decide +kernel) v142 v146
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v148 : validate B148=true := checked_row (by decide +kernel) v139 v147
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v149 : validate B149=true := checked_row (by decide +kernel) v132 v148
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v150 : validate B150=true := checked_row (by decide +kernel) v119 v149
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v151 : validate B151=true := checked_row (by decide +kernel) v99 v150
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v152 : validate B152=true := checked_row (by decide +kernel) v62 v151
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v153 : validate B153=true := checked_row (by decide +kernel) v27 v152
theorem all_checked : validate table = true := v153
namespace Fast
open Core243Event

def window (lo hi : Nat) (ps : List Nat) : List Nat :=
  ps.filter (fun p=>lo-1<p && p≤hi)

def rowShape (parts : List Nat) (d : Nat) : Bool :=
  match parts with
  | [] => d%3!=0
  | _::_ => validShape parts (2*d-1)

def row (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  if hi+1<2*d then [] else
  if d=0 then cached present s lo hi d else
  let shape := rowShape s.parts d
  if !shape then [] else
  let fixedOK := fun p=> !(excluded present).contains p
  let fallback := fun (_ : Unit) =>
    if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> fixedOK p && !excludesComposite p) 128 (2*d)
  match lookup d table with
  | some (H,ps) =>
    if hi≤H then
      if 661<lo then window lo hi ps
      else ps.filter (fun p=>lo-1<p && p≤hi && fixedOK p)
    else fallback ()
  | none => fallback ()

def walk (emitRow : Nat → List Nat) (H : Nat) : List Nat → Nat → List Nat
  | [],d => emitRow d
  | c::cs,d =>
    let left := walk emitRow H cs d
    let z := c*d
    if z≤H then left ++ walk emitRow H cs z else left

private theorem val_double (k n : Nat) : valuation 3 k (2*n)=valuation 3 k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [valuation]
    by_cases e : n%3=0
    · have f : (2*n)%3=0 := by omega
      simp only [e,f,if_pos,show 2*n/3=2*(n/3) by omega,ih]
    · have f : (2*n)%3≠0 := by omega
      simp only [e,f,if_false]

private theorem shape_double (parts : List Nat) (z : Nat) :
    validShape parts (2*z-1) = validShape parts (z-1) := by
  by_cases h : z=0
  · simp [h]
  · simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*z),Nat.sub_add_cancel (by omega : 1≤z),val_double]

private theorem row_shape {lo hi z k : Nat} {test : Nat → Bool} {p : Nat}
    (parts : List Nat) (mem : p∈scan lo hi test k z) :
    validShape parts p = validShape parts (z-1) := by
  induction k generalizing z with
  | zero => simp [scan] at mem
  | succ k ih =>
    rw [scan] at mem
    split at mem
    · dsimp only at mem
      split at mem
      · rcases List.mem_cons.mp mem with h | h
        · rw [h]
        · exact (ih h).trans (shape_double _ _)
      · exact (ih mem).trans (shape_double _ _)
    · simp at mem

private theorem far_fixed (present : Bool) {p : Nat} (large : 661<p) :
    (excluded present).contains p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hm := List.contains_iff_mem.mp h
  have all : ((excluded present).all (fun r => decide (r≤661)))=true := by
    cases present <;> decide
  have hs := of_decide_eq_true (List.all_eq_true.mp all p hm)
  omega

private theorem shape_at (d : Nat) (pos : d≠0) (parts : List Nat) :
    rowShape parts d = validShape parts (2*d-1) := by
  unfold rowShape
  cases parts with
  | cons => rfl
  | nil =>
    simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*d),val_double]
    change (d%3!=0)=(valuation 3 (127+1) d == 0 || ([] : List Nat).contains (valuation 3 (127+1) d))
    rw [valuation]
    by_cases e : d%3=0 <;> simp [e]

private theorem filter_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=true) :
    let ps := scan 0 H (fun p=> !excludesComposite p) k z
    (if 661<lo then window lo hi ps else ps.filter (fun p=>lo-1<p && p≤hi && !(excluded present).contains p)) =
    ps.filter (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p)) := by
  dsimp only
  split
  · rename_i far
    unfold window
    apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    by_cases le : lo-1<p
    · rw [far_fixed present (by omega : 661<p)]
      simp
    · simp [le]
  · apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    simp

private theorem no_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=false) :
    (scan 0 H (fun p=> !excludesComposite p) k z).filter
      (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p))=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  simp [row_shape parts hp,shape]

private theorem fallback (present : Bool) (parts : List Nat) (lo hi d : Nat) (pos : 0<d)
    (shape : validShape parts (2*d-1)=true) :
    (if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> !(excluded present).contains p && !excludesComposite p) 128 (2*d)) =
    scan (lo-1) hi (fun p=> (!(excluded present).contains p && validShape parts p) && !excludesComposite p) 128 (2*d) := by
  rw [scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p && validShape parts p) 128 (2*d) (by omega)]
  rw [← filter_rows present parts lo hi hi 128 (2*d) shape]
  split
  · simpa only [window,Bool.and_true,Bool.true_and] using
      (scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun _=>true) 128 (2*d) (by omega))
  · exact scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p) 128 (2*d) (by omega)

theorem row_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    row present s lo hi d=cached present s lo hi d := by
  unfold row
  by_cases out : hi+1<2*d
  · simp only [out,if_true,cached]
  simp only [out,if_false]
  by_cases zd : d=0
  · simp [zd]
  rw [if_neg zd,shape_at d zd s.parts]
  cases hs : validShape s.parts (2*d-1) with
  | false =>
    simp only [Bool.not_false,if_true]
    rw [cached_eq all_checked,scan_filter (lo:=lo-1) (H:=hi) le_rfl _ 128 (2*d) (by omega)]
    exact (no_rows present s.parts lo hi hi 128 (2*d) hs).symm
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    cases h : lookup d table with
    | none => rw [cached_eq all_checked]; exact fallback present s.parts lo hi d (by omega) hs
    | some ent =>
      obtain ⟨H,ps⟩ := ent
      by_cases inside : hi≤H
      · have he := (lookup_sound d table all_checked h).2
        simp only [inside,if_true,cached,out,if_false,h]
        rw [he]
        exact filter_rows present s.parts lo hi H 128 (2*d) hs
      · simp only [inside,if_false]
        rw [cached_eq all_checked]
        exact fallback present s.parts lo hi d (by omega) hs

private theorem products_pos {U : Nat} {xs : List Nat} (positive : ∀c∈xs,0<c) {u : Nat} (mem : u∈products U xs) : 0<u := by
  induction xs generalizing u with
  | nil =>
    by_cases hu : 1≤U
    · simp [products,hu] at mem
      omega
    · simp [products,hu] at mem
  | cons c cs ih =>
    rw [products,List.mem_append] at mem
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    rcases mem with left|right
    · exact ih tail left
    · obtain ⟨v,hv,eq⟩ := List.mem_map.mp (List.mem_filter.mp right).1
      rw [←eq]
      exact Nat.mul_pos (positive c (by simp)) (ih tail hv)

private theorem flat_filter {α β : Type} (xs : List α) (check : α → Bool) (f : α → List β)
    (empty : ∀x,check x=false → f x=[]) :
    (xs.filter check).flatMap f=xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : check x <;> simp [h,ih,empty]

private theorem walk_eq (emitRow : Nat → List Nat) (H U : Nat) (upper : H≤U) (up : 0<U)
    (dead : ∀k,H<k → emitRow k=[]) (xs : List Nat) (positive : ∀c∈xs,0<c)
    (d : Nat) (dpos : 0<d) :
    walk emitRow H xs d=(products U xs).flatMap (fun u=>emitRow (d*u)) := by
  induction xs generalizing d with
  | nil => simp [walk,products,show 1≤U by omega]
  | cons c cs ih =>
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    have cp := positive c (by simp)
    rw [walk,products,List.flatMap_append,ih tail d dpos]
    have ignored (x : Nat) (no : decide (x≤U)=false) : emitRow (d*x)=[] := by
      apply dead
      have big := of_decide_eq_false no
      have le : x≤d*x := by simpa only [one_mul] using Nat.mul_le_mul_right x (show 1≤d by omega)
      omega
    rw [flat_filter _ _ _ ignored,List.flatMap_map]
    by_cases yes : c*d≤H
    · rw [if_pos yes,ih tail (c*d) (Nat.mul_pos cp dpos)]
      simp only [Nat.mul_left_comm,Nat.mul_comm]
    · rw [if_neg yes]
      have empty : (products U cs).flatMap (fun x=>emitRow (d*(c*x)))=[] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro x hx
        apply dead
        have xp := products_pos tail hx
        have le := Nat.mul_le_mul_left (c*d) (show 1≤x by omega)
        calc
          H < c*d := Nat.lt_of_not_ge yes
          _ ≤ (c*d)*x := by simpa only [mul_one] using le
          _ = d*(c*x) := by ac_rfl
      rw [empty,List.append_nil]

def emit (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  match s.parts with
  | [] => row present s lo hi d
  | _::_ => (List.range (s.parts.sum+1)).flatMap (fun j=>row present s lo hi (3^j*d))

private theorem emit_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    emit present s lo hi d=(List.range (s.parts.sum+1)).flatMap (fun j=>cached present s lo hi (3^j*d)) := by
  unfold emit
  cases hp : s.parts with
  | nil => simp [row_eq]
  | cons j js => simp only [row_eq]

private theorem emit_dead (present : Bool) (s : Node) (lo hi d : Nat) (large : (hi+1)/2<d) :
    emit present s lo hi d=[] := by
  have out : hi+1<2*d := by omega
  unfold emit
  split
  · simp only [row,out,if_true]
  · apply List.flatMap_eq_nil_iff.mpr
    intro x _
    have positive : 1≤3^x := Nat.one_le_pow x 3 (by decide)
    have le : d≤3^x*d := by simpa only [one_mul] using Nat.mul_le_mul_right d positive
    simp only [row,show hi+1<2*(3^x*d) by omega,if_true]

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  if s.openPrimes.contains 0 then choicesRow present s lo hi else
  (walk (emit present s lo hi) ((hi+1)/2) s.openPrimes 1).insertionSort (·≤·)

theorem choices_eq (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=choicesRow present s lo hi := by
  unfold choices
  split
  · rfl
  · rename_i h
    have positive : ∀r∈s.openPrimes,0<r := by
      intro r hr
      by_contra! no
      have eq : r=0 := by omega
      exact h (List.contains_iff_mem.mpr (eq ▸ hr))
    rw [walk_eq _ _ (hi+1) (by omega) (by omega) (emit_dead _ _ _ _) _ positive 1 (by decide)]
    simp only [one_mul,choicesRow,emit_eq]

end Fast


end RowCache
def tableChoices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  RowCache.Fast.choices present s lo hi

theorem tableChoices_correct (present : Bool) (s : Node) (lo hi : Nat) :
    tableChoices present s lo hi=choicesReference present s lo hi := by
  rw [←baseline_eq_reference]
  simp only [tableChoices,RowCache.Fast.choices_eq,RowCache.choicesRow,baseline,RowCache.cached_eq RowCache.all_checked]

end

end OMA.ElevenCensusReplay


namespace PP77DyadicGroups
def against (price : Nat→Nat) (reject : Nat→Bool) : Nat→Nat→Nat→Nat
  | 0,z,cap => min cap (z-1)
  | n+1,z,cap =>
    if cap≤z-1 then cap else
    if reject (z-1) then against price reject n (2*z) cap
    else min cap (min (price (z-1)) (2*z-1))

theorem against_le (price : Nat→Nat) (reject : Nat→Bool) (n z c : Nat) :
    against price reject n z c≤c := by
  induction n generalizing z with
  | zero => exact min_le_left _ _
  | succ n ih => unfold against; split; · exact le_rfl
                 split; · exact ih _
                 exact min_le_left _ _

theorem against_good (price : Nat→Nat) (reject : Nat→Bool) {p}
    (ok : reject p=false) (he : p≤price p) (n z c k : Nat) (form : p+1=2^k*z) :
    against price reject n z c≤price p := by
  have low : z≤p+1 := by rw [form]; exact Nat.le_mul_of_pos_left _ (by positivity)
  induction n generalizing z k with
  | zero => exact (min_le_right _ _).trans (by omega)
  | succ n ih =>
    unfold against
    split
    · omega
    · cases k with
      | zero =>
        have eq : z-1=p := by simpa using congrArg (fun t:Nat=>t-1) form.symm
        rw [eq,ok]; exact (min_le_right _ _).trans (min_le_left _ _)
      | succ k =>
        have eq : p+1=2^k*(2*z) := by simpa [pow_succ,Nat.mul_assoc] using form
        have more : 2*z≤p+1 := by rw [eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
        split
        · exact ih (2*z) k eq more
        · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by omega))

def group (row : Nat→Nat→Nat) (x : Nat) : List Nat→Nat→Nat→Nat
  | [],d,c => row d c
  | q::qs,d,c =>
    if c ≤ max x (2*d-1) then c else
    group row x qs (d*q) (group row x qs d c)

theorem group_le (row : Nat→Nat→Nat) (h : ∀d c,row d c≤c) (x : Nat)
    (qs : List Nat) (d c : Nat) : group row x qs d c≤c := by
  induction qs generalizing d c with
  | nil => exact h _ _
  | cons q qs ih =>
    unfold group
    split
    · exact le_rfl
    · exact (ih _ _).trans (ih _ _)

theorem group_good {row : Nat→Nat→Nat} (h : ∀d c,row d c≤c) {x p v}
    (lo : x≤p) (large : p≤v)
    (good : ∀d c k,1≤k → p+1=2^k*d → row d c≤v)
    {us qs : List Nat} (sub : us.Sublist qs) (positive : ∀q∈us,0<q)
    (d c k : Nat) (hk : 1≤k) (form : p+1=2^k*(d*us.prod)) :
    group row x qs d c≤v := by
  have up : 2*d≤p+1 := by
    have positiveProd := List.prod_pos positive
    have h2 : 2≤2^k := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hk
    rw [form,←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right d h2).trans (Nat.le_mul_of_pos_right _ positiveProd)
  induction sub generalizing d c with
  | slnil => exact good d c k hk (by simpa using form)
  | cons q hsub ih =>
    unfold group
    split
    · omega
    · exact (group_le row h x _ _ _).trans (ih positive d c form up)
  | @cons_cons us qs q hsub ih =>
    unfold group
    split
    · omega
    · have tail : ∀ i ∈ us, 0 < i := fun i hi=>positive i (List.mem_cons_of_mem q hi)
      have eq := form
      rw [List.prod_cons,←Nat.mul_assoc d] at eq
      have z : 2*(d*q)≤p+1 := by
        rw [eq]
        have h2 : 2≤2^k := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hk
        simpa only [Nat.mul_assoc] using (Nat.mul_le_mul_right (d*q) h2).trans (Nat.le_mul_of_pos_right _ (List.prod_pos tail))
      exact ih tail _ _ eq z

def limits (row : Nat→Nat→Nat) (x : Nat) (seed : Nat→Nat) : List Nat→List (Nat×Nat)
  | [] => []
  | r::rs => (r, max 2 (group row x rs r (seed r))) :: limits row x seed rs

theorem keys (row : Nat→Nat→Nat) (x : Nat) (seed : Nat→Nat) (rs : List Nat) :
    (limits row x seed rs).map Prod.fst=rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [limits,ih]

theorem charge {row : Nat→Nat→Nat} (h : ∀d c,row d c≤c) {x p v}
    (lo : x≤p) (large : p≤v) (v2 : 2≤v)
    (good : ∀d c k,1≤k → p+1=2^k*d → row d c≤v)
    (seed : Nat→Nat) {us qs : List Nat} (sub : us.Sublist qs)
    (pos : ∀ q ∈ us, 0<q) (ne : us≠[]) (k : Nat) (hk : 1≤k)
    (form : p+1=2^k*us.prod) :
    ∃ pair∈limits row x seed qs,pair.1∈us ∧ pair.2≤v := by
  induction sub with
  | slnil => exact (ne rfl).elim
  | cons q sub ih =>
    obtain ⟨e,mem,inside,le⟩:=ih pos ne form
    exact ⟨e,List.mem_cons_of_mem _ mem,inside,le⟩
  | @cons_cons us qs r sub ih =>
    refine ⟨_,List.mem_cons_self, List.mem_cons_self, max_le v2 ?_⟩
    exact group_good h lo large good sub (fun q hq=>pos q (List.mem_cons_of_mem r hq))
      r (seed r) k hk (by simpa using form)

theorem lookup_of_member {P : List (Nat×Nat)} (nd : (P.map Prod.fst).Nodup)
    {r v : Nat} (mem : (r,v)∈P) : P.lookup r=some v := by
  induction P with
  | nil => simp at mem
  | cons e es ih =>
    rcases e with ⟨q,u⟩
    rcases List.mem_cons.mp mem with eq|tail
    · cases eq; simp
    · have diff : r≠q := by
        intro eq
        have bad : r∈es.map Prod.fst := List.mem_map_of_mem (f:=Prod.fst) tail
        exact (List.nodup_cons.mp nd).1 (eq ▸ bad)
      rw [List.lookup_cons,beq_eq_false_iff_ne.mpr diff]
      exact ih (List.nodup_cons.mp nd).2 tail

end PP77DyadicGroups
namespace PP77ZeroBudget
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenPartitionBridge
open OMA.ElevenReplaySound OMA.ElevenParentRapid
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

open PP77DyadicGroups

theorem grouped {a s S x} {side : Bool} (st : Realizes side a s S)
    (empty : s.parts=[]) (least : ∀p∈S,x≤p)
    (os : List Nat) (perm : os.Perm s.openPrimes) (row : Nat→Nat→Nat) (seed : Nat→Nat)
    (low : ∀d c,row d c≤c)
    (sound : ∀p∈S,∀d c k,1≤k → p+1=2^k*d → row d c≤PP77DeepHeight.fast s p) :
    let P := limits row x seed os
    let F := fun r=>max 2 ((P.lookup r).getD 2)
    (∏p∈S,AW p) ≤ (∏r∈s.openPrimes.toFinset,BW (F r))*
      OMA.ElevenReplayCap.val (PP77RootHeight.tail s x) := by
  intro P F
  have none {p} (h : p∈S) : cost p=0 := by
    have b := (Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) h).trans st.state.total.le
    simpa [empty] using b
  have moved : os.toFinset=s.openPrimes.toFinset := by
    ext r
    simpa only [List.mem_toFinset] using perm.mem_iff (a:=r)
  have nd : os.Nodup := perm.nodup_iff.mpr st.nodup
  have hbound := owned_forest st F 1 (OMA.ElevenReplayCap.val (PP77RootHeight.tail s x))
    (fun _ _=>le_max_left _ _)
  rw [one_mul] at hbound
  apply hbound
  · intro p root nonempty
    classical
    let us := os.filter (fun r=>decide (r∈used p))
    have incl := root_old st root
    have mem := (Finset.mem_filter.mp root).1
    have pp := (st.state.future _ mem).1
    have h5 := (st.state.future _ mem).2
    have eq : us.toFinset=used p := by
      ext r
      simp only [us,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
      intro hr
      exact List.mem_toFinset.mp (moved.symm ▸ incl hr)
    have val : us.prod = ∏r∈used p,r := by
      have ndus : us.Nodup := nd.filter _
      have h := List.prod_toFinset id ndus
      simpa only [eq,List.map_id_fun,id_eq] using h.symm
    have ne : us≠[] := by
      intro e
      rw [e,List.toFinset_nil] at eq
      exact nonempty.ne_empty eq.symm
    have shape := candidate_shape ((graph st.state).2.2 p mem)
    rw [none mem,pow_zero,mul_one,←val] at shape
    have even : 2∣p+1 := by
      obtain ⟨k,hk⟩:=pp.odd_of_ne_two (by omega)
      exact ⟨k+1,by omega⟩
    have p2 := pp.two_le
    have fast := PP77DeepHeight.fast_ge s p2
    obtain ⟨v,hv,inU,le⟩ := charge low (least p mem) fast (p2.trans fast) (sound p mem)
      seed (List.filter_sublist (l:=os) (p:=fun r=>decide (r∈used p)))
      (fun q h=>((used_iff.mp (eq ▸ List.mem_toFinset.mpr h)).1).pos) ne _
      (Nat.prime_two.factorization_pos_of_dvd (by omega) even) shape
    have inP : (v.1,v.2)∈P := hv
    have lookup := lookup_of_member (P:=P) (by rw [show P.map Prod.fst=os from keys _ _ _ _]; exact nd) inP
    exact ⟨v.1,eq ▸ List.mem_toFinset.mpr inU,by simpa [F,lookup] using max_le (p2.trans fast) le⟩
  · intro R sub ternary
    have e : R=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      have z := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) (ternary p hp).1
      have zn := none (sub hp)
      exact (Nat.ne_of_gt z) zn)
    simp [e]
  · intro R sub shape
    exact PP77RootHeight.tail_bound s x R (fun p h=>(st.state.future p (sub h)).1) shape
      (fun p h=>least p (sub h))

theorem dyadic_start {p d x k : Nat} (hd : 0<d) (hx : x≤p) (hk : 1≤k)
    (form : p+1=2^k*d) : max 1 (Nat.log2 (x/d)+1) ≤ k := by
  apply max_le hk
  by_cases h0 : x/d=0
  · simpa [h0] using hk
  have less : x/d < 2^k := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  exact (Nat.log2_lt (by omega)).mpr less


open OMA.ElevenReplayCap
private theorem rapid_inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [OMA.ElevenReplayCap.val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem rapid_fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]


def reject (side : Bool) (p : Nat) := (excluded side).contains p || excludesComposite p
def row (side : Bool) (s : Node) (x d c : Nat) :=
  against (PP77DeepHeight.fast s) (reject side) 17 (2^(max 1 (Nat.log2 (x/d)+1))*d) c
theorem row_sound {a s S x} {side : Bool} (st : Realizes side a s S)
    (least : ∀p∈S,x≤p) {p} (mem : p∈S) (d c k : Nat) (one : 1≤k)
    (form : p+1=2^k*d) : row side s x d c≤PP77DeepHeight.fast s p := by
  have hd : 0<d := by by_contra! z; simp [show d=0 by omega] at form
  obtain ⟨n,e⟩:=Nat.exists_eq_add_of_le (dyadic_start hd (least p mem) one form)
  have free : p∉excluded side := fun h=>Finset.disjoint_left.mp st.fixed (List.mem_toFinset.mpr h) mem
  have composite : excludesComposite p=false := Bool.eq_false_iff.mpr
    (fun h=>excludesComposite_sound h (st.state.future p mem).1)
  have ok : reject side p=false := by simp [reject,free,composite]
  apply against_good _ _ ok (PP77DeepHeight.fast_ge _ (st.state.future p mem).1.two_le) _ _ _ n
  rw [form,e,pow_add]
  ring


end PP77ZeroBudget

/-! Use one table of checked dyadic primality tests for the catalogue and the root weights. -/
namespace PP77SharedRows
open OMA.ElevenCensusReplay OMA.ElevenReplaySound PP77DyadicGroups
open OMA.ElevenCensusReplay.RowCache
open PP77ZeroBudget

theorem listed (accept : Nat→Bool) (n z H p j : Nat) (jlt : j<n)
    (pos : 0<p) (high : p ≤ H) (yes : accept p=true) (form : p+1=2^j*z) :
    p∈scan 0 H accept n z := by
  have fits : z ≤ H+1 := by
    have u : z ≤ p+1 := by rw [form]; exact Nat.le_mul_of_pos_left _ (by positivity)
    omega
  induction n generalizing z j with
  | zero => omega
  | succ n ih =>
    rw [scan,if_pos fits]
    cases j with
    | zero =>
      have eq : z-1=p := by simpa using congrArg (fun t:Nat=>t-1) form.symm
      simp [eq,pos,yes]
    | succ j =>
      have eq : p+1=2^j*(2*z) := by simpa [pow_succ,Nat.mul_assoc] using form
      have f : 2*z ≤ H+1 := by
        have h : 2*z ≤ p+1 := by rw [eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
        omega
      have mem:=ih (2*z) j (by omega) eq f
      dsimp only
      split <;> first | exact mem | exact List.mem_cons_of_mem _ mem

def improve (s : Node) (x q cap : Nat) : Nat :=
  if x ≤ q && q<cap then min cap (PP77DeepHeight.fast s q) else cap

def scanned (s : Node) (x : Nat) : List Nat→Nat→Nat
  | [],c => c
  | q::qs,c => scanned s x qs (improve s x q c)

theorem improves (s : Node) (x q cap : Nat) : improve s x q cap ≤ cap := by
  unfold improve; split <;> first | exact min_le_left _ _ | exact le_rfl

theorem scanned_le (s : Node) (x : Nat) (qs : List Nat) (c : Nat) : scanned s x qs c ≤ c := by
  induction qs generalizing c with
  | nil => exact le_rfl
  | cons q qs ih => exact (ih _).trans (improves _ _ _ _)

theorem price_mem (s : Node) {x p} (least : x ≤ p) (p2 : 2 ≤ p) (qs : List Nat) (c : Nat)
    (mem : p∈qs) : scanned s x qs c ≤ PP77DeepHeight.fast s p := by
  induction qs generalizing c with
  | nil => simp at mem
  | cons q qs ih =>
    rcases List.mem_cons.mp mem with eq|tail
    · subst q
      apply (scanned_le s x qs (improve s x p c)).trans
      unfold improve
      split
      · exact min_le_right _ _
      · have large := PP77DeepHeight.fast_ge s p2
        simp_all
        omega
    · exact ih _ tail

def shared (side : Bool) (s : Node) (x d c : Nat) :=
  match lookup d table with
  | none => PP77ZeroBudget.row side s x d c
  | some (H,ps) =>
    let maxP:=min H (2^128-1)
    if maxP<x then PP77ZeroBudget.row side s x d c else
    let v:=scanned s x ps c
    if v ≤ maxP+1 then v else PP77ZeroBudget.row side s (maxP+1) d v

theorem shared_le (side : Bool) (s : Node) (x d c : Nat) : shared side s x d c ≤ c := by
  unfold shared
  split
  · exact against_le _ _ _ _ _
  · dsimp only
    split
    · exact against_le _ _ _ _ _
    · split
      · exact scanned_le _ _ _ _
      · exact (against_le _ _ _ _ _).trans (scanned_le _ _ _ _)

theorem shared_good {side : Bool} {a s S x} (st : Realizes side a s S) (least : ∀p∈S,x ≤ p)
    {p} (mem : p∈S) (d c k : Nat) (one : 1 ≤ k) (form : p+1=2^k*d) :
    shared side s x d c  ≤  PP77DeepHeight.fast s p := by
  unfold shared
  cases e : lookup d table with
  | none => exact PP77ZeroBudget.row_sound st least mem d c k one form
  | some ent =>
    obtain ⟨H,ps⟩:=ent
    let m:=min H (2^128-1)
    change (if m<x then _ else _) ≤ _
    split
    · exact PP77ZeroBudget.row_sound st least mem d c k one form
    · obtain ⟨hd,eq⟩:=lookup_sound d table all_checked e
      have p2 := (st.state.future _ mem).1.two_le
      by_cases ph : p ≤ m
      · have ksmall : k ≤ 128 := by
          have h : 2^k ≤ p+1 := by rw [form]; exact Nat.le_mul_of_pos_right _ hd
          have upper := ph.trans (min_le_right H _)
          have ulim : 2^k ≤ 2^128 := by omega
          exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ulim
        have present : p∈ps := by
          rw [eq]
          cases k with
          | zero => omega
          | succ j =>
            apply listed _ 128 (2*d) H p j (by omega) (by omega) (ph.trans (min_le_left _ _))
            · have c0 : excludesComposite p=false := Bool.eq_false_iff.mpr (fun h=>excludesComposite_sound h (st.state.future _ mem).1)
              simp [c0]
            · simpa [pow_succ,Nat.mul_assoc] using form
        have ub := price_mem s (least p mem) p2 ps c present
        dsimp only
        split
        · exact ub
        · exact (against_le _ _ _ _ _).trans ub
      · have pbound : m+1 ≤ p := by omega
        dsimp only
        split
        · exact le_trans (by assumption) (pbound.trans (PP77DeepHeight.fast_ge s p2))
        · have raw : 0<d := hd
          obtain ⟨n,ee⟩:=Nat.exists_eq_add_of_le (PP77ZeroBudget.dyadic_start hd pbound one form)
          have free : p∉excluded side := fun t=>Finset.disjoint_left.mp st.fixed (List.mem_toFinset.mpr t) mem
          have comp : excludesComposite p=false := Bool.eq_false_iff.mpr (fun h=>excludesComposite_sound h (st.state.future p mem).1)
          have ok : PP77ZeroBudget.reject side p=false := by simp [PP77ZeroBudget.reject,free,comp]
          apply against_good _ _ ok (PP77DeepHeight.fast_ge s p2) _ _ _ n
          rw [form,ee,pow_add]; ring

end PP77SharedRows
namespace PP77DyadicPrices
open OMA.ElevenCensusReplay OMA.ElevenReplaySound OMA.ElevenParentRapid
open PP77DeepHeight PP77DyadicGroups

def guide : Node := ⟨[],[],1,0,23⟩

def ceilingPrice (z : Nat) :=
  against (fast guide) excludesComposite 128 z (2^180)

abbrev Entries := List (Nat×Nat)

def pick (k : Nat) : Entries → Option Nat
  | []=>none
  | (i,h)::es=>if i≤k then some h else pick k es

def checks (d : Nat) (entries : Entries) : Bool :=
  entries.all (fun p=>decide (p.2≤ceilingPrice (2^p.1*d)))

private theorem pick_bound {d k h : Nat} (xs : Entries) (valid : checks d xs=true)
    (found : pick k xs=some h) : ∃i≤k,h≤ceilingPrice (2^i*d) := by
  induction xs with
  | nil=>simp [pick] at found
  | cons a xs ih=>
    obtain ⟨i,w⟩:=a
    simp only [checks,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at valid
    simp only [pick] at found
    split at found
    · rename_i small
      cases found;exact ⟨i,small,valid.1⟩
    · exact ih valid.2 found

inductive Prices where
  | nil
  | branch (d : Nat) (es : Entries) (left right : Prices)

def Prices.lookup (d k : Nat) : Prices → Option Nat
  | .nil=>none
  | .branch r es l t=>if d<r then l.lookup d k else if r<d then t.lookup d k else pick k es

def Prices.valid : Prices → Bool
  | .nil=>true
  | .branch d es l r=>checks d es && l.valid && r.valid

theorem branch_valid {d es l r} (numeric : checks d es=true)
    (left : Prices.valid l=true) (right : Prices.valid r=true) :
    Prices.valid (.branch d es l r)=true := by simp [Prices.valid,numeric,left,right]

theorem numeric_sound (t : Prices) (yes : t.valid=true) {d k h}
    (found : t.lookup d k=some h) : ∃i≤k,h≤ceilingPrice (2^i*d) := by
  induction t with
  | nil=>simp [Prices.lookup] at found
  | branch q es l r il ir=>
    simp only [Prices.valid,Bool.and_eq_true] at yes
    unfold Prices.lookup at found
    split at found
    · exact il yes.1.2 found
    · split at found
      · exact ir yes.2 found
      · have eq : d=q := by omega
        subst q;exact pick_bound es yes.1.1 found

def exponent (x d : Nat) := max 1 (Nat.log2 (x/d)+1)
def start (x d : Nat) := 2^(exponent x d)*d
def value (t : Prices) (side : Bool) (s : Node) (x d c : Nat) : Nat :=
  if enabled s && s.parts.isEmpty then
    match t.lookup d (exponent x d) with
    | some h=>if h+1<start x d then PP77SharedRows.shared side s x d c else min c h
    | none=>PP77SharedRows.shared side s x d c
  else PP77SharedRows.shared side s x d c

theorem value_le (t : Prices) (side : Bool) (s : Node) (x d c : Nat) :
    value t side s x d c≤c := by
  unfold value
  split
  · split
    · split
      · exact PP77SharedRows.shared_le ..
      · exact min_le_left _ _
    · exact PP77SharedRows.shared_le ..
  · exact PP77SharedRows.shared_le ..

theorem value_good (t : Prices) (valid : t.valid=true) {side a s S x}
    (st : Realizes side a s S) (least : ∀p∈S,x≤p)
    {p} (mem : p∈S) (d c k : Nat) (one : 1≤k) (form : p+1=2^k*d) :
    value t side s x d c≤fast s p := by
  unfold value
  split
  · rename_i active
    simp only [Bool.and_eq_true,List.isEmpty_iff] at active
    split
    · rename_i h found
      split
      · exact PP77SharedRows.shared_good st least mem d c k one form
      · obtain ⟨en,empty⟩:=active
        have pos : 0<d := by
          cases d with
          | zero=>simp at form
          | succ n=>omega
        have small := PP77ZeroBudget.dyadic_start pos (least p mem) one form
        change exponent x d≤k at small
        obtain ⟨i,le,cap⟩:=numeric_sound _ valid found
        obtain ⟨j,eq⟩:=Nat.exists_eq_add_of_le (le.trans small)
        have pretty : p+1=2^j*(2^i*d) := by rw [form,eq,pow_add];ring
        have prime := (st.state.future p mem).1
        have notReject : excludesComposite p=false := Bool.eq_false_iff.mpr (fun yes=>excludesComposite_sound yes prime)
        have bound := against_good (fast guide) excludesComposite notReject (fast_ge guide prime.two_le) 128
          (2^i*d) (2^180) j pretty
        have same : fast guide p=fast s p := by
          rw [fast_eq,fast_eq];change (if enabled guide then height false 3 p else p) = _;rw [show enabled guide=true by decide];simp [effective,en,empty]
        rw [←same]
        exact (min_le_right _ _).trans (cap.trans bound)
    · exact PP77SharedRows.shared_good st least mem d c k one form
  · exact PP77SharedRows.shared_good st least mem d c k one form

private def B0 : Prices := (.branch 1123 [(20,10606435120525223149961215),(8,1128486228),(2,251893)] (.branch 383 [(17,201783290189140),(13,32988948),(9,3006804),(5,187924)] (.branch 73 [(20,304955897105312858222906),(12,73356628),(8,286548),(3,17908)] (.branch 61 [(26,64275617240404),(20,3923072340),(18,61298004),(14,10508228),(10,957780),(6,59860)] (.branch 47 [(15,27743903086859165630463)] .nil .nil) .nil) (.branch 281 [(3,148044659381588)] (.branch 127 [(26,76766789545528952593842175),(3,8167707988)] .nil .nil) .nil)) (.branch 563 [(5,17679700)] (.branch 487 [(6,501124257108)] (.branch 431 [(7,14881394368707908948),(3,48801)] .nil .nil) .nil) (.branch 761 [(31,400932333770068),(23,1566141928788),(1,6117741908)] (.branch 751 [(14,3018675540),(4,10337928)] .nil .nil) .nil))) (.branch 3371 [(2,6937535403348)] (.branch 1723 [(8,104741697829650),(2,422708)] (.branch 1523 [(15,48974091604),(3,47826260)] (.branch 1151 [(11,2654025303604961738751),(3,2259028)] .nil .nil) .nil) (.branch 2927 [(6,24095124444500)] (.branch 1951 [(18,7811611034),(12,336091076),(8,7658324),(4,478644)] .nil .nil) .nil)) (.branch 4603 [(2,5306897685705316630527)] (.branch 4453 [(8,293257503659348),(1,1092468)] (.branch 3431 [(6,7725925160754085887)] .nil .nil) .nil) (.branch 6007 [(1,94317908)] .nil .nil))))
private def B1 : Prices := (.branch 15583 [(8,64139788899668),(1,3823028)] (.branch 9137 [(7,48881830)] (.branch 7747 [(14,2040750847382868),(2,112281441)] (.branch 6737 [(5,3199564795587),(1,51649)] (.branch 6143 [(15,3236435382850900),(13,192906580),(9,48226644),(3,3014164),(1,47095)] .nil .nil) .nil) (.branch 9007 [(2,130543299)] (.branch 8191 [(8,2157711396787540),(6,1377959),(2,344488)] .nil .nil) .nil)) (.branch 13487 [(19,1776404200248660),(9,6776444244),(1,6617620)] (.branch 9343 [(16,689391719522673362993151),(1,586790228)] (.branch 9271 [(16,38159531726164),(4,582268244),(2,142154)] .nil .nil) .nil) (.branch 15493 [(8,1116388304429617512447),(1,3800948)] (.branch 13807 [(1,55497807188)] .nil .nil) .nil))) (.branch 18541 [(18,298105263444),(16,3193984964),(14,1164473684),(10,194078946),(8,18194900),(1,3119124)] (.branch 17141 [(11,36989846414446384468),(1,33642068)] (.branch 16381 [(12,276170199610512724),(1,64300884)] (.branch 15607 [(6,140575358768742662143),(1,957228)] .nil .nil) .nil) (.branch 18287 [(13,6300458772),(10,143565140),(1,8972820)] (.branch 18013 [(4,81123340087824744447)] .nil .nil) .nil)) (.branch 21023 [(7,10562852180),(1,2578820)] (.branch 20513 [(17,2833058400791696856404),(11,1766846813),(3,40260180)] (.branch 20231 [(3,39706708)] .nil .nil) .nil) (.branch 22889 [(3,26389220318946120433663)] .nil .nil))))
private def B2 : Prices := (.branch 6091 [(6,23909204),(1,373580)] B0 B1)
private def B3 : Prices := (.branch 36551 [(7,78876137698759103828),(3,4138696)] (.branch 31231 [(1,1944107066788090800)] (.branch 26951 [(1,3466581071188)] (.branch 24571 [(6,395056600404),(1,1507020)] (.branch 23371 [(6,15656783415)] .nil .nil) .nil) (.branch 28031 [(15,57687942714708),(11,880248148),(7,55015508),(1,3173970)] (.branch 27959 [(9,251832283963303395327),(1,12663275)] .nil .nil) .nil)) (.branch 35687 [(5,82288619469809096065023),(1,1094400)] (.branch 35551 [(12,142898713940),(4,139549524),(1,545114)] (.branch 31463 [(5,988022100)] .nil .nil) .nil) (.branch 36527 [(2,1202764073227604)] (.branch 35767 [(1,80540123936080265215)] .nil .nil) .nil))) (.branch 48767 [(7,6272671110484),(1,5982084)] (.branch 46751 [(3,1468106068)] (.branch 41351 [(8,11639271761962336255)] (.branch 36767 [(1,21194732479939971383295)] .nil .nil) .nil) (.branch 48641 [(1,410023645664335188)] (.branch 46831 [(2,735309140)] .nil .nil) .nil)) (.branch 54823 [(1,57766920720831828)] (.branch 54737 [(3,1178665895)] (.branch 53951 [(11,7775158511880500150271),(1,105887828)] .nil .nil) .nil) (.branch 55553 [(1,27016671106352363)] .nil .nil))))
private def B4 : Prices := (.branch 95377 [(2,6431911392040015188)] (.branch 82051 [(4,184762426512688283647),(1,862706)] (.branch 74167 [(14,298117322068),(1,1074942266)] (.branch 73727 [(9,2370789791060),(1,36175380)] (.branch 73091 [(3,82293150091034230783)] .nil .nil) .nil) (.branch 81979 [(10,329517978964),(1,80448724)] (.branch 80923 [(1,317649748)] .nil .nil) .nil)) (.branch 93487 [(1,6304456004148221268)] (.branch 92957 [(7,46705562964),(1,11402724)] (.branch 84023 [(1,42216740180)] .nil .nil) .nil) (.branch 93503 [(1,3006713386324)] (.branch 93497 [(8,515403505428)] .nil .nil) .nil))) (.branch 123077 [(1,15097444)] (.branch 107791 [(1,26444724)] (.branch 107623 [(1,108148774228)] (.branch 98047 [(1,105791478659273807188)] .nil .nil) .nil) (.branch 111179 [(1,125176425742856093695)] (.branch 107903 [(5,9294012180),(3,2269044),(1,827255)] .nil .nil) .nil)) (.branch 136847 [(3,1126527329981780)] (.branch 131071 [(20,2107381208404),(10,131711325524),(6,118730160),(1,7420634)] (.branch 125779 [(8,129426915677524),(4,30857780),(1,1928610)] .nil .nil) .nil) (.branch 142423 [(1,10262658715663810428927)] .nil .nil))))
private def B5 : Prices := (.branch 61849 [(1,8913380267303609827327)] B3 B4)
private def B6 : Prices := (.branch 23363 [(7,11738568020),(1,2485579)] B2 B5)
private def B7 : Prices := (.branch 213841 [(2,859542738260)] (.branch 187003 [(8,3006665151828),(1,45878068)] (.branch 146191 [(2,2350483068244)] (.branch 144103 [(1,35353268)] (.branch 143743 [(4,36977979512148),(1,2034515)] .nil .nil) .nil) (.branch 149503 [(1,2403733951828)] (.branch 146203 [(1,573895508)] .nil .nil) .nil)) (.branch 195071 [(7,1568191894868),(1,23928708)] (.branch 194911 [(1,47818164)] (.branch 190753 [(1,3066958271828)] .nil .nil) .nil) (.branch 209897 [(1,14770188296659140607)] (.branch 196583 [(5,1543307604),(1,6028544)] .nil .nil) .nil))) (.branch 247777 [(1,15196988)] (.branch 220543 [(2,3718173758177236308)] (.branch 218947 [(6,3437759828),(1,13428748)] (.branch 218821 [(2,3689142253157438804)] .nil .nil) .nil) (.branch 246083 [(1,482978900)] (.branch 242653 [(1,273202990095083241471)] .nil .nil) .nil)) (.branch 284407 [(6,1143185691988),(1,17443628)] (.branch 262111 [(2,1053565998420),(1,1004757)] (.branch 249727 [(14,68979786014186913748308),(10,3921046868),(1,245065428)] .nil .nil) .nil) (.branch 292223 [(1,573536340)] .nil .nil))))
private def B8 : Prices := (.branch 393143 [(1,202272580916564)] (.branch 336019 [(1,1217526074)] (.branch 294911 [(1,39775657035509880148)] (.branch 292381 [(2,2642962925)] (.branch 292367 [(1,35863684)] .nil .nil) .nil) (.branch 335507 [(1,1806139624)] (.branch 323431 [(1,5200177091924)] .nil .nil) .nil)) (.branch 374723 [(13,173793990812),(7,2941825364),(1,31519556)] (.branch 371831 [(1,45611268)] (.branch 365737 [(1,394625618636029908308)] .nil .nil) .nil) (.branch 374783 [(7,3012911519060),(1,11493344)] (.branch 374771 [(1,46658445104366787976)] .nil .nil) .nil))) (.branch 437641 [(1,28145857418580)] (.branch 427963 [(1,1679897428)] (.branch 427681 [(1,4496759)] (.branch 426611 [(1,15010040161188708351)] .nil .nil) .nil) (.branch 431611 [(1,5941363883)] (.branch 428117 [(3,52515684),(1,2250671)] .nil .nil) .nil)) (.branch 499651 [(14,125522990420),(1,7845186900)] (.branch 499423 [(8,281150154587531902975),(1,122525108)] (.branch 448439 [(1,3520545108)] .nil .nil) .nil) (.branch 499711 [(8,128550977230164),(1,84065666)] .nil .nil))))
private def B9 : Prices := (.branch 292363 [(1,19253906027926868)] B7 B8)
private def B10 : Prices := (.branch 645737 [(3,727035228144835493887),(1,4950649)] (.branch 569983 [(1,2346055913264468)] (.branch 547387 [(2,8594705748)] (.branch 524287 [(6,539492676359508),(2,32156268),(1,2009765)] (.branch 524221 [(20,134856190547284),(1,526781994324)] .nil .nil) .nil) (.branch 569923 [(1,5133410020859750383615)] (.branch 565531 [(1,39795706263538499583)] .nil .nil) .nil)) (.branch 584581 [(1,2349747492180)] (.branch 584447 [(1,1147074644)] (.branch 570991 [(14,150413110507033940),(1,8965320020)] .nil .nil) .nil) (.branch 597943 [(1,10080827645791393108)] (.branch 584767 [(1,82298638853080088575)] .nil .nil) .nil))) (.branch 747871 [(1,46970287444)] (.branch 657511 [(1,722940989890625535)] (.branch 656407 [(10,10306465108),(2,644154068)] (.branch 647417 [(1,20330620244)] .nil .nil) .nil) (.branch 743711 [(1,23354508628)] (.branch 741701 [(1,1455711828)] .nil .nil) .nil)) (.branch 780161 [(7,1605575365711188),(3,95699748),(1,5981233)] (.branch 770047 [(1,176870614005)] (.branch 749543 [(7,23537648980),(1,91943940)] .nil .nil) .nil) (.branch 780287 [(9,392049481044),(1,382860820)] .nil .nil))))
private def B11 : Prices := (.branch 1040257 [(18,299833666404451203678207),(1,261334750548)] (.branch 863231 [(11,433724085588),(7,1694234708),(3,105889668),(1,6618103)] (.branch 839101 [(10,13814993519990100),(1,760096412)] (.branch 822707 [(3,413363098964),(1,6307419)] (.branch 786431 [(1,113336651473683409272831)] .nil .nil) .nil) (.branch 856487 [(13,430335612244),(1,1680998484)] (.branch 854603 [(1,17891208759)] .nil .nil) .nil)) (.branch 984551 [(1,17320404362215817215)] (.branch 896927 [(3,1802617574740),(1,6876439)] (.branch 875911 [(2,53722540),(1,3357657)] .nil .nil) .nil) (.branch 1006231 [(1,169276802)] (.branch 999241 [(11,67385528704965104980),(6,980588500),(1,61286780)] .nil .nil) .nil))) (.branch 1139311 [(1,17469434)] (.branch 1115507 [(1,4906051669462089727)] (.branch 1048573 [(12,16859130058068),(1,4115998548)] (.branch 1048447 [(14,240815774416),(2,16462015828),(1,4019045)] .nil .nil) .nil) (.branch 1137559 [(1,1116324564)] (.branch 1131001 [(1,71032894804)] .nil .nil) .nil)) (.branch 1178623 [(1,1184380966228)] (.branch 1149943 [(4,72222553428),(1,17632458)] (.branch 1143889 [(1,3006792)] .nil .nil) .nil) (.branch 1186561 [(14,298089436500),(1,18630589780)] .nil .nil))))
private def B12 : Prices := (.branch 786271 [(12,182333583674),(1,3086375764)] B10 B11)
private def B13 : Prices := (.branch 503407 [(1,2214007400015331327)] B9 B12)
private def B14 : Prices := (.branch 142621 [(4,36689344288084),(1,2186854)] B6 B13)
private def B15 : Prices := (.branch 1712849 [(1,881263021217108)] (.branch 1495231 [(4,23477120340),(1,15284582)] (.branch 1311203 [(1,1764654459)] (.branch 1293973 [(1,182110510019608838143)] (.branch 1251293 [(5,176103834016603439103),(1,38372984)] .nil .nil) .nil) (.branch 1484711 [(7,46623884628),(3,182124548),(1,11382783)] (.branch 1312813 [(1,4756826426)] .nil .nil) .nil)) (.branch 1572607 [(14,56659138393601868824575),(1,24692026708)] (.branch 1568767 [(18,110931466214410929946580308),(6,394107737428),(1,96217708)] (.branch 1498361 [(1,3083634673538388)] .nil .nil) .nil) (.branch 1706083 [(1,120054918172861530111)] (.branch 1705499 [(1,52301968)] .nil .nil) .nil))) (.branch 1979041 [(1,31819348399444)] (.branch 1753489 [(1,1720757204)] (.branch 1726447 [(2,111032401220948),(1,6618045)] (.branch 1726183 [(1,27753855669588)] .nil .nil) .nil) (.branch 1793983 [(4,4039690585154502262783),(1,27507738)] (.branch 1793683 [(1,27503138)] .nil .nil) .nil)) (.branch 1994623 [(1,489347508)] (.branch 1983103 [(1,33433487049521190228)] (.branch 1982089 [(1,69738556889180930047)] .nil .nil) .nil) (.branch 2080387 [(6,32664849748),(1,127597068)] .nil .nil))))
private def B16 : Prices := (.branch 2569337 [(1,1412507953587552255)] (.branch 2301671 [(11,296053175047508),(1,4517412948)] (.branch 2227447 [(1,586764470472496468)] (.branch 2190973 [(1,9018067490526548)] (.branch 2176907 [(1,4272542804)] .nil .nil) .nil) (.branch 2242847 [(1,1015837163)] (.branch 2242787 [(1,17194699)] .nil .nil) .nil)) (.branch 2352769 [(2,8524986997),(1,9018946)] (.branch 2339327 [(1,2633848051374435074047)] (.branch 2334767 [(1,82147310868726022143)] .nil .nil) .nil) (.branch 2373247 [(2,85505234438865180164095),(1,9097445)] (.branch 2358911 [(1,169977451209602625437695)] .nil .nil) .nil))) (.branch 2966317 [(1,181934108)] (.branch 2625383 [(9,82444027220),(5,1288187924),(3,80511744),(1,20127935)] (.branch 2605151 [(3,5113043028),(1,19972823)] (.branch 2582947 [(1,2534731988)] .nil .nil) .nil) (.branch 2690783 [(1,86525707900244)] (.branch 2684063 [(1,1348587771220)] .nil .nil) .nil)) (.branch 2974787 [(1,364907204)] (.branch 2968117 [(3,190887503418708)] (.branch 2967101 [(1,1563215149095277908)] .nil .nil) .nil) (.branch 2991641 [(1,13157376262525681663)] .nil .nil))))
private def B17 : Prices := (.branch 2096893 [(1,9443566533435801468927)] B15 B16)
private def B18 : Prices := (.branch 3452923 [(1,248809323778224242556927)] (.branch 3290827 [(1,201837388)] (.branch 3137153 [(11,98514969940),(7,6157185620),(1,355222246)] (.branch 3121087 [(1,14056126250190899249151)] (.branch 3120643 [(1,112433013215650773991423)] .nil .nil) .nil) (.branch 3145721 [(7,6473910058308948),(1,385875108)] (.branch 3145327 [(10,28330587010316720144383),(1,3086614228)] .nil .nil) .nil)) (.branch 3425951 [(3,440664052815188),(1,26265623)] (.branch 3418663 [(1,3435364308308)] (.branch 3291011 [(1,6459157588)] .nil .nil) .nil) (.branch 3452893 [(1,847109748)] (.branch 3452671 [(1,55512615179604)] .nil .nil) .nil))) (.branch 3587711 [(1,15778919846399442943)] (.branch 3578369 [(1,8057770647497067200511)] (.branch 3559937 [(5,7154656957780)] (.branch 3550793 [(3,7482931533374117204),(1,27222745)] .nil .nil) .nil) (.branch 3587707 [(6,901308536148),(1,220046028)] (.branch 3587657 [(7,28165499220),(1,440085924)] .nil .nil) .nil)) (.branch 3995647 [(1,1052551955736778068)] (.branch 3989017 [(1,1002126169428)] (.branch 3966337 [(1,3892298708)] .nil .nil) .nil) (.branch 3995801 [(1,30634473)] .nil .nil))))
private def B19 : Prices := (.branch 5169169 [(6,81162845524),(1,317042364)] (.branch 4681471 [(2,4594083540)] (.branch 4603061 [(1,41460687608727325376511)] (.branch 4514977 [(1,17307410)] (.branch 4353533 [(1,2187400729940)] .nil .nil) .nil) (.branch 4674823 [(1,1146889908)] (.branch 4669409 [(1,615018741030540628)] .nil .nil) .nil)) (.branch 4746493 [(8,80021971751413306708),(1,1164472948)] (.branch 4705537 [(6,4842009719559508),(1,288606268)] (.branch 4681727 [(1,143014310)] .nil .nil) .nil) (.branch 5165521 [(10,83052100670804),(6,5069097940),(1,79204654)] (.branch 5138647 [(2,5650002127536259071)] .nil .nil) .nil))) (.branch 6152191 [(6,24149400404),(4,377334380),(1,64685892)] (.branch 5933819 [(1,2687563558)] (.branch 5260109 [(1,161310008)] (.branch 5210021 [(1,639095908)] .nil .nil) .nil) (.branch 5983807 [(1,98517645587207508)] (.branch 5980867 [(2,98469241305781588)] .nil .nil) .nil)) (.branch 6290681 [(1,809140873418068)] (.branch 6273923 [(5,49254478164),(1,192400304)] (.branch 6233351 [(1,12233990228)] .nil .nil) .nil) (.branch 6291437 [(11,3161086383444),(7,8467195668),(1,771749604)] .nil .nil))))
private def B20 : Prices := (.branch 4194271 [(16,75557269250763510513663),(4,263422588244),(1,64312154)] B18 B19)
private def B21 : Prices := (.branch 3120517 [(2,6862089452345360383),(1,11961980)] B17 B20)
private def B22 : Prices := (.branch 7157503 [(4,2014657990231450451967),(1,109748378)] (.branch 6904451 [(1,55505452356948)] (.branch 6851777 [(1,53791017300)] (.branch 6716273 [(1,210908882260)] (.branch 6582143 [(1,216737348406564180)] .nil .nil) .nil) (.branch 6899663 [(1,121380155139773431807)] (.branch 6898589 [(1,3792539410373804031)] .nil .nil) .nil)) (.branch 7101203 [(7,55749177684),(1,871080900)] (.branch 7060211 [(1,908121917969748)] (.branch 7006303 [(2,28838015490413908)] .nil .nil) .nil) (.branch 7157431 [(1,1204084391)] (.branch 7110023 [(1,3488651284)] .nil .nil) .nil))) (.branch 7995331 [(6,128550253712724),(1,336260776)] (.branch 7876927 [(2,123678256468)] (.branch 7876711 [(1,506572246963540)] (.branch 7856479 [(1,481864044)] .nil .nil) .nil) (.branch 7977547 [(1,561369964008290910207)] (.branch 7928863 [(3,7967598138708)] .nil .nil) .nil)) (.branch 8773229 [(1,1102011143508)] (.branch 8772331 [(1,23058697)] (.branch 7995391 [(12,8034451150164),(6,31384574804),(2,289815233),(1,30648997)] .nil .nil) .nil) (.branch 8775911 [(1,275587007828)] .nil .nil))))
private def B23 : Prices := (.branch 10350061 [(1,2400144114923)] (.branch 9412511 [(3,4729247126868),(1,72162583)] (.branch 9357311 [(1,329231111974920650751)] (.branch 9199543 [(1,9693545977945085268)] (.branch 9198493 [(1,5056925005758070783)] .nil .nil) .nil) (.branch 9410693 [(1,18470053460)] (.branch 9361931 [(8,293989598548)] .nil .nil) .nil)) (.branch 9568183 [(1,161311703132892648788)] (.branch 9492991 [(1,596210464084)] (.branch 9435641 [(1,21247174645800887123967)] .nil .nil) .nil) (.branch 10331527 [(1,39604185)] (.branch 9989831 [(1,19606708308)] .nil .nil) .nil))) (.branch 10671943 [(1,2618183348)] (.branch 10492189 [(1,27579467)] (.branch 10420603 [(1,2680706846512468)] (.branch 10358783 [(3,317669344)] .nil .nil) .nil) (.branch 10501531 [(1,2638208619860)] (.branch 10493239 [(1,2636125492564)] .nil .nil) .nil)) (.branch 11899331 [(1,418670489512173371391)] (.branch 11876927 [(1,364225760)] (.branch 10735873 [(1,2633867508)] .nil .nil) .nil) (.branch 11961473 [(7,6154193296774484),(1,1467274020)] .nil .nil))))
private def B24 : Prices := (.branch 9119683 [(1,139835138)] B22 B23)
private def B25 : Prices := (.branch 13703681 [(1,15067356602833043455)] (.branch 12581357 [(1,25187254532442)] (.branch 12465941 [(1,1603435683468628)] (.branch 12451969 [(4,195512515924),(1,176243252)] (.branch 11992703 [(1,1008757645)] .nil .nil) .nil) (.branch 12484543 [(1,439260806271022923775)] (.branch 12482321 [(1,25688681060062548)] .nil .nil) .nil)) (.branch 13651219 [(1,1876209252977082367)] (.branch 13651097 [(3,1714723394900)] (.branch 13137031 [(1,201434474)] .nil .nil) .nil) (.branch 13703527 [(1,215163645268)] (.branch 13668121 [(1,13412982740)] .nil .nil) .nil))) (.branch 14350631 [(2,252458970406763626495)] (.branch 14229389 [(1,6981886868)] (.branch 13797247 [(3,227158444452697428)] (.branch 13703803 [(1,13770750645588)] .nil .nil) .nil) (.branch 14350559 [(1,7889303242792763391)] (.branch 14240183 [(1,7154875520340)] .nil .nil) .nil)) (.branch 15988771 [(1,140638717026781626367)] (.branch 15973933 [(1,1051981970626925908)] (.branch 14351863 [(2,252480643979970347007)] .nil .nil) .nil) (.branch 15990781 [(1,288064301411852829589503)] .nil .nil))))
private def B26 : Prices := (.branch 18874367 [(3,37044090964),(1,144703479)] (.branch 18255361 [(1,1119662140)] (.branch 17552383 [(1,4515361853887828)] (.branch 17526661 [(1,67185532)] (.branch 16777183 [(1,154742200539395318154788863)] .nil .nil) .nil) (.branch 18230071 [(1,40088350079364104191)] (.branch 17963657 [(1,8814167700)] .nil .nil) .nil)) (.branch 18874111 [(1,1157612140)] (.branch 18822917 [(1,36943111764)] (.branch 18395863 [(1,72209894228)] .nil .nil) .nil) (.branch 18874313 [(1,144703065)] .nil .nil))) (.branch 20717287 [(1,1270660268)] (.branch 20020687 [(1,176103825220510416895)] (.branch 19134103 [(8,5385771196304293101567),(1,4694233268)] (.branch 18986881 [(4,20006450749920073044),(1,291132174)] .nil .nil) .nil) (.branch 20663233 [(1,1360801286124295508)] (.branch 20509711 [(1,5637666431706333183)] .nil .nil) .nil)) (.branch 21332279 [(1,2679561786708)] (.branch 21331591 [(1,1371891387684180)] (.branch 21005311 [(6,21107928946004),(1,1288325740)] .nil .nil) .nil) (.branch 21342499 [(1,224401131)] .nil .nil))))
private def B27 : Prices := (.branch 16646017 [(10,74966995958402941714431),(2,16335291348),(1,63809730)] B25 B26)
private def B28 : Prices := (.branch 11961847 [(2,3288047466544365567)] B24 B27)
private def B29 : Prices := (.branch 6565003 [(1,1688851258365268)] B21 B28)
private def B30 : Prices := (.branch 1195813 [(8,17747519189306),(1,270805650)] B14 B29)
private def B31 : Prices := (.branch 26122883 [(1,12817627924)] (.branch 24948263 [(1,191270015)] (.branch 23982271 [(2,23534601940)] (.branch 23923693 [(4,5417796321),(1,366829958)] (.branch 23732909 [(1,11644947348)] .nil .nil) .nil) (.branch 23986111 [(4,108023840561667355181055),(1,367787034)] (.branch 23983247 [(3,34657528903511370253),(1,183871559)] .nil .nil) .nil)) (.branch 24966167 [(5,49000263764),(1,399458671)] (.branch 24966041 [(1,822083860309562708)] (.branch 24952831 [(1,275105651899010)] .nil .nil) .nil) (.branch 25161727 [(1,106051510410463761748)] (.branch 25100287 [(2,226083286360185009864703),(1,96217765)] .nil .nil) .nil))) (.branch 27620051 [(3,232825682129373713748),(1,211753723)] (.branch 27354779 [(1,13422078228)] (.branch 26656919 [(1,6987951374335)] (.branch 26274137 [(1,52804989834580)] .nil .nil) .nil) (.branch 27593233 [(1,108312637268)] (.branch 27551207 [(1,9269800388)] .nil .nil) .nil)) (.branch 28480063 [(1,1875587733986301268)] (.branch 28276229 [(1,3886255321894617087)] (.branch 28008961 [(2,439778032980),(1,73623553)] .nil .nil) .nil) (.branch 28703743 [(1,112671759188)] .nil .nil))))
private def B32 : Prices := (.branch 36119329 [(1,94942235)] (.branch 31981567 [(1,2304514771582792826355711)] (.branch 31975711 [(1,7844707764)] (.branch 31715329 [(1,130540621635343700)] (.branch 31507603 [(1,7729865268)] .nil .nil) .nil) (.branch 31981507 [(6,1125249242249585229823),(1,1810645318)] (.branch 31977481 [(6,125522272084),(1,1961285500)] .nil .nil) .nil)) (.branch 33548287 [(1,8837446124111746388)] (.branch 33292033 [(1,535274810856788)] (.branch 33288097 [(1,292805197744283058175)] .nil .nil) .nil) (.branch 35638391 [(1,17906248209748)] (.branch 33554167 [(6,302229067995854787313663),(1,2057988908)] .nil .nil) .nil))) (.branch 37650043 [(1,165586640259065577471)] (.branch 36478903 [(1,143191853908)] (.branch 36474523 [(1,586443411248468)] (.branch 36457879 [(1,2344703225058644)] .nil .nil) .nil) (.branch 37356287 [(5,18769392457044)] (.branch 36830951 [(1,75798287303923028)] .nil .nil) .nil)) (.branch 38268133 [(1,10322708434729649395028)] (.branch 37748651 [(3,1185408304468)] (.branch 37703173 [(1,2185809551989)] .nil .nil) .nil) (.branch 38272951 [(6,9389630644),(1,2347407660)] .nil .nil))))
private def B33 : Prices := (.branch 31252541 [(1,17181266113523089407)] B31 B32)
private def B34 : Prices := (.branch 47970751 [(1,47075296980)] (.branch 42010343 [(1,20613074964)] (.branch 41682343 [(1,163617090388)] (.branch 41435131 [(2,2728758832440628564)] (.branch 41083043 [(1,884651729128)] .nil .nil) .nil) (.branch 42006127 [(1,189178777904477731028991)] (.branch 41973247 [(1,43190579509941588)] .nil .nil) .nil)) (.branch 47589821 [(1,364855293)] (.branch 46448599 [(1,408566197555237486591)] (.branch 43005829 [(1,164855676)] .nil .nil) .nil) (.branch 47964541 [(1,753107246420)] (.branch 47595917 [(1,5838432484)] .nil .nil) .nil))) (.branch 50200193 [(3,24631561364),(1,384868145)] (.branch 49929287 [(1,6124659204)] (.branch 49217527 [(2,6926751133040541433855)] (.branch 47972291 [(1,5431939410)] .nil .nil) .nil) (.branch 49938431 [(1,7028209351345850810367)] (.branch 49930303 [(1,449732187970591917080575)] .nil .nil) .nil)) (.branch 50317313 [(1,885191531551111774207)] (.branch 50200573 [(1,13541446569535061972308)] (.branch 50200543 [(1,3617330347977544982069247)] .nil .nil) .nil) (.branch 54814597 [(1,860662259028)] .nil .nil))))
private def B35 : Prices := (.branch 63463423 [(4,3985841435988),(1,973105818)] (.branch 57259649 [(1,15739412469468102655)] (.branch 55245823 [(1,13553641908)] (.branch 55239823 [(1,847010618)] (.branch 54815231 [(1,6724001668)] .nil .nil) .nil) (.branch 56951753 [(1,299403500)] (.branch 55246783 [(1,121488960611434889215)] .nil .nil) .nil)) (.branch 61254373 [(1,61553621030228)] (.branch 57394049 [(1,6654742853158)] (.branch 57260023 [(1,57539757299028)] .nil .nil) .nil) (.branch 63463297 [(1,255093345441108)] (.branch 63455677 [(1,15941419783508)] .nil .nil) .nil))) (.branch 64435793 [(1,346878124967)] (.branch 63932689 [(1,62739278804)] (.branch 63926143 [(1,15683213748)] (.branch 63831577 [(1,3915003388)] .nil .nil) .nil) (.branch 63963007 [(6,257101950440788),(2,3923064428)] (.branch 63962953 [(4,2250496338252473040895),(1,980765278)] .nil .nil) .nil)) (.branch 66584449 [(1,734095391760616)] (.branch 66576067 [(6,9594622417055781616615423),(1,4083332108)] (.branch 66572383 [(1,4046955556579130130)] .nil .nil) .nil) (.branch 67108351 [(4,4214762354004),(1,1028994714)] .nil .nil))))
private def B36 : Prices := (.branch 54814951 [(2,60269676000471678975),(1,210123977)] B34 B35)
private def B37 : Prices := (.branch 38273023 [(1,35501537976949)] B33 B36)
private def B38 : Prices := (.branch 82008599 [(1,40238885908)] (.branch 75497467 [(3,1242993414834050388)] (.branch 72807961 [(1,19179412431517865300)] (.branch 72387841 [(1,2630985232)] (.branch 72380221 [(1,1191670947943634260)] .nil .nil) .nil) (.branch 73653191 [(1,37006505694548)] (.branch 72808447 [(1,4465584748)] .nil .nil) .nil)) (.branch 76536631 [(1,75107947220)] (.branch 76528513 [(1,1173437198)] (.branch 75938761 [(1,74521237460)] .nil .nil) .nil) (.branch 78783641 [(1,142731716370)] (.branch 76545829 [(4,4807486305620),(1,1173702710)] .nil .nil) .nil))) (.branch 95191961 [(1,47828502730068)] (.branch 83289541 [(1,81734802900)] (.branch 82869991 [(1,19217270429852)] (.branch 82828841 [(1,2601046484308)] .nil .nil) .nil) (.branch 94979617 [(1,93206664148)] (.branch 92896711 [(1,1458602224980)] .nil .nil) .nil)) (.branch 95932987 [(6,3456350116045909095612415)] (.branch 95929027 [(2,94138351828),(1,367727935)] (.branch 95694787 [(2,6733921985539046637567),(1,366830015)] .nil .nil) .nil) (.branch 95944691 [(1,3159274710535329108)] .nil .nil))))
private def B39 : Prices := (.branch 106565827 [(1,6536037388)] (.branch 100388513 [(1,769645265)] (.branch 99856417 [(1,1644040173691163988)] (.branch 99745031 [(1,801858549798228)] (.branch 99615751 [(4,400409628595540)] .nil .nil) .nil) (.branch 100382767 [(1,403492681110868)] (.branch 99876737 [(1,3514100277626414301183)] .nil .nil) .nil)) (.branch 100663097 [(1,49199839387)] (.branch 100650623 [(7,50571167421780),(5,8230984279),(1,3086619104)] (.branch 100646911 [(8,414263724888905044),(1,24692042164)] .nil .nil) .nil) (.branch 105310651 [(1,25836213044)] (.branch 105297163 [(1,3704814562890393583615)] .nil .nil) .nil))) (.branch 109630337 [(1,53791952020)] (.branch 109151863 [(1,109685106234708)] (.branch 107404441 [(4,7557915632274006605823),(1,1646868094)] (.branch 106627189 [(1,27429913180329300)] .nil .nil) .nil) (.branch 109630271 [(1,215167678548)] (.branch 109388423 [(1,15034230379072454655)] .nil .nil) .nil)) (.branch 110473183 [(1,27102754228)] (.branch 110472017 [(1,55505854813524)] (.branch 109630463 [(1,3362000864)] .nil .nil) .nil) (.branch 110480203 [(1,27104476468)] .nil .nil))))
private def B40 : Prices := (.branch 98435053 [(1,216460970708493664255)] B38 B39)
private def B41 : Prices := (.branch 127926013 [(2,31384515188)] (.branch 126011359 [(1,31656741623124)] (.branch 113909729 [(1,14308276999508)] (.branch 113771783 [(1,239762346782506702164)] (.branch 113100313 [(1,7103302858068)] .nil .nil) .nil) (.branch 114800311 [(2,28840287196500),(1,301760816)] (.branch 114519991 [(4,115079459329364),(1,1755973194)] .nil .nil) .nil)) (.branch 127789741 [(1,352221357206029)] (.branch 127648057 [(1,4385953841703550975)] (.branch 127640353 [(1,128263918671188)] .nil .nil) .nil) (.branch 127860223 [(5,31368374708)] (.branch 127836937 [(1,4392443709086498815)] .nil .nil) .nil))) (.branch 145591969 [(1,24492728955)] (.branch 140401931 [(1,275562189908)] (.branch 133168771 [(1,522731815764)] (.branch 133152769 [(1,8166703164)] .nil .nil) .nil) (.branch 143537293 [(1,9014907532628)] (.branch 140418791 [(1,17224705028)] .nil .nil) .nil)) (.branch 147324647 [(3,198273719207),(1,1129488959)] (.branch 147306101 [(7,41462981348312540512255),(1,18069548388)] (.branch 145816201 [(1,2235848414)] .nil .nil) .nil) (.branch 150577183 [(1,662245454345018540031)] .nil .nil))))
private def B42 : Prices := (.branch 172077953 [(1,5277057224)] (.branch 160165223 [(1,13795515728807)] (.branch 153064063 [(4,37551716788)] (.branch 153047683 [(1,86158186016089724420095)] (.branch 151895047 [(1,144277288112075066)] .nil .nil) .nil) (.branch 160148363 [(1,78579463444)] (.branch 153073189 [(1,9388488924)] .nil .nil) .nil)) (.branch 165627793 [(1,364219368572752756735)] (.branch 165307013 [(1,18717840240)] (.branch 165296671 [(1,166104200336724)] .nil .nil) .nil) (.branch 168021983 [(1,5276338324820)] (.branch 167891869 [(1,674848306976084)] .nil .nil) .nil))) (.branch 191864947 [(1,50541958586978096468)] (.branch 191389313 [(1,93908356244)] (.branch 190042247 [(1,95485333362004)] (.branch 189894337 [(1,11646852668)] .nil .nil) .nil) (.branch 191858053 [(1,27001620499963402256383)] (.branch 191389573 [(1,3366960975177337274367)] .nil .nil) .nil)) (.branch 199233409 [(1,209931972760411919700)] (.branch 191889371 [(1,13503014058311857209343)] (.branch 191888887 [(2,11769185068)] .nil .nil) .nil) (.branch 199466471 [(1,391486193748)] .nil .nil))))
private def B43 : Prices := (.branch 151887871 [(2,152629893879124)] B41 B42)
private def B44 : Prices := (.branch 112969841 [(1,13857633828)] B40 B43)
private def B45 : Prices := (.branch 71839021 [(1,1101531654)] B37 B44)
private def B46 : Prices := (.branch 220930547 [(1,6775203440)] (.branch 208982791 [(1,51270444724)] (.branch 200800771 [(1,11368412880)] (.branch 200777791 [(4,744955042836794)] (.branch 200776643 [(1,6304921994580)] .nil .nil) .nil) (.branch 201326143 [(1,13258567733560563028)] (.branch 200801921 [(1,6305715791188)] .nil .nil) .nil)) (.branch 219225241 [(1,482081403162991788031)] (.branch 218689553 [(1,1547649143)] (.branch 213131167 [(1,55871056642047)] .nil .nil) .nil) (.branch 219260647 [(1,13447986348)] (.branch 219258769 [(1,53791484660)] .nil .nil) .nil))) (.branch 229608871 [(1,812462157)] (.branch 225939251 [(1,248422833645500235775)] (.branch 220987111 [(1,485955796266251190271)] (.branch 220942151 [(1,1776172216440148)] .nil .nil) .nil) (.branch 229600621 [(6,14420143535444),(2,9656346116),(1,880135712)] (.branch 227806939 [(1,13972158924)] .nil .nil) .nil)) (.branch 250094423 [(1,7853631800660)] (.branch 250062467 [(1,8041091376174420)] (.branch 229636607 [(1,28168757124)] .nil .nil) .nil) (.branch 252036487 [(1,883327877)] .nil .nil))))
private def B47 : Prices := (.branch 284841569 [(1,8063207490)] (.branch 255721471 [(2,4210208860181714260)] (.branch 255295627 [(1,978633235)] (.branch 253790833 [(1,1116183887625827909631)] (.branch 252063731 [(1,126647573173588)] .nil .nil) .nil) (.branch 255327769 [(1,15660103164)] (.branch 255311743 [(2,62636480948)] .nil .nil) .nil)) (.branch 255850591 [(2,15692169580)] (.branch 255850531 [(1,62768663604)] (.branch 255813121 [(1,15689871420)] .nil .nil) .nil) (.branch 266305411 [(2,45875383148776),(1,1020837407)] (.branch 255852511 [(2,16454555891225940)] .nil .nil) .nil))) (.branch 294649013 [(3,20734081017998194245631),(1,2258975765)] (.branch 292312217 [(1,154004493234313975124)] (.branch 291791233 [(1,641655707133192175615)] (.branch 291680353 [(1,2565647517738466279423)] .nil .nil) .nil) (.branch 294613607 [(1,5182897385560459968511)] (.branch 294350653 [(1,77162257580031)] .nil .nil) .nil)) (.branch 303775741 [(4,74526315124),(1,4657894694)] (.branch 301203073 [(1,73895153908)] (.branch 299581697 [(1,9187172040)] .nil .nil) .nil) (.branch 303792127 [(1,85509881872205649805311)] .nil .nil))))
private def B48 : Prices := (.branch 252036761 [(3,478793497218262881)] B46 B47)
private def B49 : Prices := (.branch 398418431 [(1,51246699243722068)] (.branch 380678503 [(1,99792585490431)] (.branch 333423641 [(1,23462602896314281754623)] (.branch 328667419 [(1,45171706107703328767)] (.branch 306181783 [(1,86182510239152129179647)] .nil .nil) .nil) (.branch 341729441 [(1,43955059613324628)] (.branch 341390701 [(1,11730095167628115967)] .nil .nil) .nil)) (.branch 383766527 [(1,3375646070301698031615)] (.branch 383479597 [(1,376321311188)] (.branch 382991897 [(1,187921357460)] .nil .nil) .nil) (.branch 393739537 [(1,25322437496624468)] (.branch 383777657 [(1,2942295369)] .nil .nil) .nil))) (.branch 399506567 [(1,784098222164)] (.branch 399450497 [(1,12249815240)] (.branch 398982407 [(3,3132277883220),(1,3058865119)] (.branch 398932181 [(1,438630571703539859455)] .nil .nil) .nil) (.branch 399458671 [(2,100352539940180)] (.branch 399456529 [(1,98000001780)] .nil .nil) .nil)) (.branch 402603647 [(1,3160707031380)] (.branch 401603459 [(1,50445678220628)] (.branch 401555201 [(1,49257437988)] .nil .nil) .nil) (.branch 402650111 [(1,790267951188)] .nil .nil))))
private def B50 : Prices := (.branch 495876529 [(1,1900860026)] (.branch 440823527 [(1,148318224397)] (.branch 434284283 [(1,1737137131)] (.branch 421212497 [(1,51668732964)] (.branch 420159911 [(1,194867322562401)] .nil .nil) .nil) (.branch 438521221 [(1,107583872884)] (.branch 437595281 [(1,3354897153)] .nil .nil) .nil)) (.branch 455638789 [(1,1788534126420)] (.branch 451934963 [(1,221749421844)] (.branch 441902567 [(1,216826859540)] .nil .nil) .nil) (.branch 459201241 [(1,4039176831749354160127)] (.branch 455639297 [(1,223567015060)] .nil .nil) .nil))) (.branch 511442941 [(1,538906733049560782164)] (.branch 507707383 [(8,285813847611506211946495),(1,124557544628)] (.branch 504073523 [(1,989328301140)] (.branch 503974613 [(1,132113920950271)] .nil .nil) .nil) (.branch 510655051 [(1,31320176460)] (.branch 510593689 [(1,70175462265567838207)] .nil .nil) .nil)) (.branch 511705021 [(2,502153193940)] (.branch 511701181 [(3,32908864757519700)] (.branch 511595011 [(1,526432586916255060)] .nil .nil) .nil) (.branch 532672417 [(1,18741744521185480146943)] .nil .nil))))
private def B51 : Prices := (.branch 402651967 [(1,395135796948)] B49 B50)
private def B52 : Prices := (.branch 306151423 [(1,20161958690935887188)] B48 B51)
private def B53 : Prices := (.branch 597700591 [(1,1608805065053)] (.branch 584588747 [(1,4481847059)] (.branch 579053971 [(2,568244963540),(1,2048960204)] (.branch 575574101 [(1,65172698204)] (.branch 574248841 [(1,2031957436)] .nil .nil) .nil) (.branch 583663543 [(1,38437842712138175828)] (.branch 582360931 [(1,142872548404)] .nil .nil) .nil)) (.branch 589226933 [(1,647861864232290091007)] (.branch 588774301 [(1,591650659718484)] (.branch 586005767 [(1,4492710879)] .nil .nil) .nil) (.branch 597603199 [(1,10513146657546157686783)] (.branch 589298587 [(1,2368710028121428)] .nil .nil) .nil))) (.branch 602406887 [(1,302674922722644)] (.branch 602302721 [(1,662238845180623978495)] (.branch 602280227 [(1,4617481739)] (.branch 598473991 [(1,9396839624020)] .nil .nil) .nil) (.branch 602406527 [(1,4842795869492564)] (.branch 602308481 [(1,10595922853881599492095)] .nil .nil) .nil)) (.branch 612366631 [(1,21545735399888484564991)] (.branch 607551487 [(1,2560704710311547327828)] (.branch 603319813 [(1,158156669059071)] .nil .nil) .nil) (.branch 656069527 [(1,22542377298937511935)] .nil .nil))))
private def B54 : Prices := (.branch 767557631 [(3,1506459777108),(1,5431946310)] (.branch 688801793 [(1,86520852419924)] (.branch 672098047 [(1,10552835468628)] (.branch 666882407 [(1,1308867870804)] (.branch 662853991 [(1,650480716500)] .nil .nil) .nil) (.branch 688162309 [(1,675316612564)] (.branch 672169951 [(8,94599510651663892348927),(1,164905694644)] .nil .nil) .nil)) (.branch 765859609 [(1,46972722684)] (.branch 765534271 [(1,187811074484)] (.branch 756110023 [(1,194509791359751508)] .nil .nil) .nil) (.branch 767532991 [(2,188301427124)] (.branch 767376901 [(1,47065783260)] .nil .nil) .nil))) (.branch 798917341 [(2,14054702496982138617855)] (.branch 797868167 [(1,4077992852)] (.branch 796926007 [(1,200204814046548)] (.branch 796788221 [(1,6405446376445268)] .nil .nil) .nil) (.branch 798489101 [(1,97947996388)] (.branch 797964053 [(1,1566137448020)] .nil .nil) .nil)) (.branch 803110019 [(1,1766057608547808575487)] (.branch 803102977 [(1,201756600685908)] (.branch 799014911 [(1,1568199931988)] .nil .nil) .nil) (.branch 805169153 [(1,4115309003)] .nil .nil))))
private def B55 : Prices := (.branch 661649029 [(1,2536321276)] B53 B54)
private def B56 : Prices := (.branch 883949567 [(3,62202420946179863871487),(1,6776946679)] (.branch 877025447 [(1,241074919207986003967)] (.branch 835932161 [(1,1640656187988)] (.branch 805304831 [(1,98784059268)] (.branch 805300211 [(1,226671858136311362748415)] .nil .nil) .nil) (.branch 876900683 [(1,6722905235)] (.branch 875106623 [(1,6709150775)] .nil .nil) .nil)) (.branch 883576181 [(1,1734165517908)] (.branch 881539993 [(1,484631736326536822783)] (.branch 877043711 [(1,27541511308628)] .nil .nil) .nil) (.branch 883947601 [(1,13553863214)] (.branch 883836887 [(1,1734677196884)] .nil .nil) .nil))) (.branch 918396929 [(1,28164172488)] (.branch 903346501 [(1,236806865158143)] (.branch 903232783 [(1,3545489750868)] (.branch 896932103 [(1,28166059853140)] .nil .nil) .nil) (.branch 916159927 [(1,829899946179)] (.branch 916053121 [(1,3595813850964)] .nil .nil) .nil)) (.branch 1008131617 [(1,15829010562388)] (.branch 1005521689 [(1,1034684413567653204)] (.branch 1000377619 [(1,1099926824257369145343)] .nil .nil) .nil) (.branch 1008145667 [(1,494663473940)] .nil .nil))))
private def B57 : Prices := (.branch 1114540697 [(1,292170156474367)] (.branch 1023279391 [(1,172144830119)] (.branch 1015414657 [(1,62278765628)] (.branch 1015407037 [(1,2232903688214150119423)] (.branch 1008147043 [(2,8867755170291928530943)] .nil .nil) .nil) (.branch 1022883937 [(1,4111524263974228)] (.branch 1021186891 [(1,15658198994)] .nil .nil) .nil)) (.branch 1073602561 [(2,4315389869512020),(1,4115476482)] (.branch 1023410041 [(6,172166809181),(1,62769149180)] (.branch 1023408163 [(1,72015947211480059871231)] .nil .nil) .nil) (.branch 1073733343 [(1,67436180518228)] .nil .nil))) (.branch 1178590151 [(1,647936787703385817087)] (.branch 1158107941 [(1,17757655094)] (.branch 1148270177 [(1,8803404689)] (.branch 1140252721 [(1,39178785166960099327)] .nil .nil) .nil) (.branch 1177398913 [(1,40455118605447593983)] (.branch 1167327013 [(1,18768476713080148)] .nil .nil) .nil)) (.branch 1198326407 [(1,164696727295941935103)] (.branch 1195206269 [(1,9383166015828)] (.branch 1178596051 [(1,289148897844)] .nil .nil) .nil) (.branch 1204660241 [(1,315794454216703)] .nil .nil))))
private def B58 : Prices := (.branch 1008146791 [(1,1037385650301916500)] B56 B57)
private def B59 : Prices := (.branch 805300007 [(1,1580535480404)] B55 B58)
private def B60 : Prices := (.branch 536866807 [(1,134872395076948)] B52 B59)
private def B61 : Prices := (.branch 199721089 [(6,822054064510817620),(1,12249560124)] B45 B60)
private def B62 : Prices := (.branch 21525071 [(1,708779315916264788)] B30 B61)
private def B63 : Prices := (.branch 1322255897 [(3,664357778904404),(1,10137295209)] (.branch 1224596353 [(1,5385831717822332403711)] (.branch 1206907523 [(1,8541191700)] (.branch 1206496933 [(1,41454918959674425343)] (.branch 1204813751 [(1,42390615312925387128831)] .nil .nil) .nil) (.branch 1224579073 [(1,18776879118)] (.branch 1215159241 [(1,1192476268500)] .nil .nil) .nil)) (.branch 1281323971 [(1,84383083115729737044)] (.branch 1281323959 [(1,704415295934239342591)] (.branch 1224734359 [(1,172366037588132602314751)] .nil .nil) .nil) (.branch 1315493351 [(1,660959987258708)] (.branch 1312103929 [(1,343960172363775)] .nil .nil) .nil))) (.branch 1519042171 [(1,372671679284)] (.branch 1333694437 [(1,11731300331053327056895)] (.branch 1322372993 [(1,10138192945)] (.branch 1322359889 [(1,10885693913861281108)] .nil .nil) .nil) (.branch 1374072631 [(1,1510808835193260998655)] (.branch 1344339967 [(2,86458081014535508),(1,5153303205)] .nil .nil) .nil)) (.branch 1531117507 [(1,93908540428)] (.branch 1523042177 [(1,46706626760)] (.branch 1522728617 [(1,186788043684)] .nil .nil) .nil) (.branch 1534865347 [(1,86896991952)] .nil .nil))))
private def B64 : Prices := (.branch 1762972363 [(1,432515886388)] (.branch 1606405793 [(1,788209775764)] (.branch 1597834681 [(2,24500131774),(1,6125032942)] (.branch 1597826561 [(1,439207220747209539583)] (.branch 1596976679 [(1,877947213923800317951)] .nil .nil) .nil) (.branch 1606222327 [(1,403517314618708)] (.branch 1606107907 [(1,98507951628)] .nil .nil) .nil)) (.branch 1610416127 [(3,202285443323220),(1,12346523639)] (.branch 1610409967 [(1,14165315873622915547135)] (.branch 1610407423 [(1,395086621108)] .nil .nil) .nil) (.branch 1750705783 [(1,240615170652898328575)] (.branch 1684823111 [(1,3306746159188)] .nil .nil) .nil))) (.branch 1822530137 [(1,228929225528660)] (.branch 1793016289 [(1,6873229106)] (.branch 1767893797 [(1,6497026002272098)] (.branch 1767754577 [(1,13552785089)] .nil .nil) .nil) (.branch 1821556663 [(1,8011290926485394685951)] (.branch 1806691279 [(1,110810398444)] .nil .nil) .nil)) (.branch 2011258343 [(1,61678589184)] (.branch 1836806071 [(1,483860016247740912980)] (.branch 1832320951 [(1,6157937076)] .nil .nil) .nil) (.branch 2016263723 [(1,247328350020)] .nil .nil))))
private def B65 : Prices := (.branch 1535066111 [(1,197448373842040148)] B63 B64)
private def B66 : Prices := (.branch 2243397001 [(1,8599688502)] (.branch 2130702241 [(1,8564445726725460)] (.branch 2046816223 [(1,8034435947348)] (.branch 2042609977 [(2,8983493682891071684607),(1,7227696840)] (.branch 2030829187 [(2,136952445381514016150868),(1,7784845215)] .nil .nil) .nil) (.branch 2130434143 [(1,548055558126916948)] (.branch 2046820351 [(1,32137808604500)] .nil .nil) .nil)) (.branch 2147477503 [(1,134873040401748)] (.branch 2147205121 [(1,526780989684)] (.branch 2147074051 [(1,8198425428)] .nil .nil) .nil) (.branch 2229152641 [(1,34180340494)] (.branch 2147483647 [(1,154742504838614940324462591)] .nil .nil) .nil))) (.branch 2334654403 [(1,35798034178)] (.branch 2316249979 [(1,8878958251)] (.branch 2246704871 [(1,275595797508)] (.branch 2246688011 [(1,4409499669588)] .nil .nil) .nil) (.branch 2334654391 [(1,572768543924)] (.branch 2333293321 [(1,146543264789844)] .nil .nil) .nil)) (.branch 2409112837 [(1,37826283691348)] (.branch 2397044609 [(1,73509368008)] (.branch 2356911103 [(1,9701070435840775508)] .nil .nil) .nil) (.branch 2409627503 [(7,302674917070164),(1,202684096251)] .nil .nil))))
private def B67 : Prices := (.branch 2688659423 [(1,369526537339751366655)] (.branch 2448903073 [(1,10770389616239514222591)] (.branch 2430031081 [(1,6387510268)] (.branch 2415524351 [(1,1327948555550287986687)] (.branch 2413293061 [(1,37003826934)] .nil .nil) .nil) (.branch 2430318409 [(1,39075061192545620)] (.branch 2430205951 [(2,2500688196750628180)] .nil .nil) .nil)) (.branch 2521073141 [(1,86623413531351973887)] (.branch 2449024951 [(1,6253869200)] (.branch 2449008643 [(1,39375565864916308)] .nil .nil) .nil) (.branch 2667674497 [(1,670176744035668)] (.branch 2542627249 [(1,666534477561855)] .nil .nil) .nil))) (.branch 3062234953 [(1,3077194991490388)] (.branch 3062105857 [(1,3366820995252493484031)] (.branch 3045748417 [(1,186805902908)] (.branch 2688679933 [(1,47299757595223945904127)] .nil .nil) .nil) (.branch 3062234753 [(1,16098605557)] (.branch 3062233123 [(1,3366960925699314024447)] .nil .nil) .nil)) (.branch 3070230431 [(1,6025838925908)] (.branch 3069749261 [(1,105475781463321346047)] (.branch 3069724673 [(1,23534555825)] .nil .nil) .nil) (.branch 3187736449 [(1,224317010685496064475135)] .nil .nil))))
private def B68 : Prices := (.branch 2412989263 [(1,151548594992468)] B66 B67)
private def B69 : Prices := (.branch 2016346961 [(1,63318671500628)] B65 B68)
private def B70 : Prices := (.branch 3531909253 [(1,49990100195)] (.branch 3369918593 [(1,105824430269780)] (.branch 3220695041 [(1,414262938859558228)] (.branch 3220289603 [(1,1580088765204)] (.branch 3195539329 [(1,822054554573296980)] .nil .nil) .nil) (.branch 3361173913 [(1,881111574249471)] (.branch 3221219327 [(3,395136237444),(1,24696014839)] .nil .nil) .nil)) (.branch 3507597713 [(1,919495694876671)] (.branch 3501411493 [(1,53688309558)] (.branch 3499003289 [(1,1800241708237411668)] .nil .nil) .nil) (.branch 3508156583 [(1,1721335496724)] (.branch 3507746477 [(1,110152593368404)] .nil .nil) .nil))) (.branch 3664639639 [(2,235682728011715924),(1,9365190187)] (.branch 3635815553 [(1,28543575968084)] (.branch 3613850503 [(1,14185567841108)] (.branch 3535798267 [(1,216862293708)] .nil .nil) .nil) (.branch 3645505463 [(1,25798961737)] (.branch 3644912119 [(1,55888652490)] .nil .nil) .nil)) (.branch 4022086373 [(1,30835995525)] (.branch 3673438213 [(1,944994350886376788)] (.branch 3664641829 [(1,56191174710)] .nil .nil) .nil) (.branch 4029255353 [(1,129566067471504724)] .nil .nil))))
private def B71 : Prices := (.branch 4677558271 [(1,164576950674057668329471)] (.branch 4260632449 [(1,4384201788133561684)] (.branch 4084475713 [(1,8981857079624336408575)] (.branch 4061659009 [(1,45854620577903051687)] (.branch 4061140087 [(1,3985332138708)] .nil .nil) .nil) (.branch 4093478401 [(1,15691667202)] (.branch 4090766377 [(1,250900337788)] .nil .nil) .nil)) (.branch 4493409461 [(1,9247459868713243988)] (.branch 4294434817 [(1,2360890508008799338495)] (.branch 4261412863 [(1,4797924345469659630272511)] .nil .nil) .nil) (.branch 4669128193 [(1,71593298958)] (.branch 4557010457 [(1,1194592949239807)] .nil .nil) .nil))) (.branch 5289239677 [(1,324406700188)] (.branch 4860673921 [(1,4769941341140)] (.branch 4826001541 [(1,295994761180)] (.branch 4714388423 [(3,37011092046164),(1,31687578805)] .nil .nil) .nil) (.branch 4898909623 [(1,673301011739030061055)] (.branch 4898413441 [(1,1230585955865940)] .nil .nil) .nil)) (.branch 5496776801 [(1,674271287588)] (.branch 5376682943 [(1,738965676836673028095)] (.branch 5293187629 [(1,21276186459854164)] .nil .nil) .nil) (.branch 6092262401 [(1,43114472375)] .nil .nil))))
private def B72 : Prices := (.branch 4032527311 [(1,16597924049264661844)] B70 B71)
private def B73 : Prices := (.branch 6441656321 [(1,3541338013538134786047)] (.branch 6391939457 [(1,2150613687016)] (.branch 6375468961 [(2,28039609020577893842943),(1,24439297682)] (.branch 6139506713 [(1,660263297280)] (.branch 6139123751 [(1,753065846788)] .nil .nil) .nil) (.branch 6387874733 [(1,802385203795284)] (.branch 6375472771 [(1,410023621161211220)] .nil .nil) .nil)) (.branch 6440609921 [(1,790048150308)] (.branch 6440329381 [(1,101121758387540)] (.branch 6425661089 [(1,113041425336052716929023)] .nil .nil) .nil) (.branch 6441639871 [(2,382411387804541557)] (.branch 6441271103 [(1,12642068084820)] .nil .nil) .nil))) (.branch 7015492927 [(1,1839069377855487)] (.branch 6739018151 [(1,51665805823)] (.branch 6722562689 [(1,52776598817108)] (.branch 6442431487 [(2,56668226648853809463295)] .nil .nil) .nil) (.branch 7011745511 [(1,3854747860175335456767)] (.branch 6739292407 [(1,1766665068740607)] .nil .nil) .nil)) (.branch 7071058769 [(1,124395381395247180283903)] (.branch 7070445287 [(1,15548073613221034983423)] (.branch 7053180647 [(1,590636482126733)] .nil .nil) .nil) (.branch 7226728933 [(1,102286009512)] .nil .nil))))
private def B74 : Prices := (.branch 8168935843 [(1,280682498310457524223)] (.branch 8044854397 [(1,30838608520)] (.branch 7347219871 [(2,118129815826290004)] (.branch 7290812801 [(1,55896231473)] (.branch 7238710021 [(1,443974214620)] .nil .nil) .nil) (.branch 7348406081 [(1,3692152747087188)] (.branch 7347224503 [(1,112657442378)] .nil .nil) .nil)) (.branch 8065167233 [(1,1037384737705252180)] (.branch 8065054819 [(1,123664173890)] (.branch 8045034113 [(1,3947430071444)] .nil .nil) .nil) (.branch 8122778491 [(1,31137317547)] (.branch 8065751783 [(1,61837430335)] .nil .nil) .nil))) (.branch 8588861443 [(1,4721776512967727120383)] (.branch 8185988641 [(1,463452895366)] (.branch 8181517147 [(1,281114788624225796095)] (.branch 8170488121 [(1,501123271420)] .nil .nil) .nil) (.branch 8588345347 [(1,18885971144764811116543)] (.branch 8522760577 [(1,9370874355162390986751)] .nil .nil) .nil)) (.branch 9355061273 [(1,77011057587587994964)] (.branch 9114154979 [(1,71552192688468)] (.branch 8986820327 [(1,48378878249485)] .nil .nil) .nil) (.branch 9427068647 [(1,4625548349460)] .nil .nil))))
private def B75 : Prices := (.branch 7228882561 [(1,1987060107911662403583)] B73 B74)
private def B76 : Prices := (.branch 6124469123 [(1,12604189073726592340)] B72 B75)
private def B77 : Prices := (.branch 3191865343 [(1,13137750708861621588)] B69 B76)
private def B78 : Prices := (.branch 12767436263 [(1,6264555393044)] (.branch 9796817539 [(1,600871475724)] (.branch 9637035137 [(1,295535744200)] (.branch 9636941441 [(1,77472168898024788)] (.branch 9636935681 [(1,1182130776868)] .nil .nil) .nil) (.branch 9720805267 [(1,596209389708)] (.branch 9651998479 [(1,37887311362900)] .nil .nil) .nil)) (.branch 12184175483 [(1,24487398483252564)] (.branch 12152028697 [(1,11925190827988)] (.branch 10754719463 [(1,329811396864)] .nil .nil) .nil) (.branch 12278249033 [(1,24098110102100)] (.branch 12248940161 [(1,6733926067475964755967)] .nil .nil) .nil))) (.branch 12880634191 [(1,808972523910484)] (.branch 12849770497 [(1,13222447010953909588)] (.branch 12848993921 [(1,103294124314416468)] (.branch 12782367137 [(1,97998148049)] .nil .nil) .nil) (.branch 12851245961 [(1,452163019696923373207551)] (.branch 12851118337 [(1,826489621362070868)] .nil .nil) .nil)) (.branch 12882526211 [(1,442640230128862363647)] (.branch 12881223937 [(1,7081527749359022637055)] (.branch 12881213699 [(1,3376732883910655)] .nil .nil) .nil) (.branch 12882796543 [(1,50569270696788)] .nil .nil))))
private def B79 : Prices := (.branch 14694439741 [(2,922889186080084)] (.branch 14106361013 [(1,29030963791193789780)] (.branch 14030415143 [(1,430266064384)] (.branch 14005637869 [(1,859012455964)] (.branch 13478036021 [(1,14819257324673272119295)] .nil .nil) .nil) (.branch 14106352583 [(3,113402134539883860),(1,108148703135)] (.branch 14032699111 [(1,3857278960406609526783)] .nil .nil) .nil)) (.branch 14658567809 [(1,115079529679188)] (.branch 14658320641 [(1,616487085243)] (.branch 14656990081 [(1,56185128642)] .nil .nil) .nil) (.branch 14694438851 [(1,118129808663467348)] (.branch 14692561187 [(1,112642969099)] .nil .nil) .nil))) (.branch 16371946051 [(1,62759126527)] (.branch 16090066463 [(1,4217914382876671)] (.branch 16088346641 [(1,1973503854628)] (.branch 14696288897 [(1,1704009826964400)] .nil .nil) .nil) (.branch 16366174207 [(2,147413392120251645735993343)] (.branch 16338015769 [(1,16033039474644)] .nil .nil) .nil)) (.branch 17176674313 [(1,67424172236628)] (.branch 16374560767 [(1,16068902299348)] (.branch 16374007297 [(1,60753229959316715)] .nil .nil) .nil) (.branch 18375938341 [(1,281764387894)] .nil .nil))))
private def B80 : Prices := (.branch 12882804607 [(6,453273390840407102849023),(1,790145349228)] B78 B79)
private def B81 : Prices := (.branch 19323396101 [(1,2370336588388)] (.branch 19126126337 [(1,586534541000)] (.branch 18840776509 [(1,72222976616)] (.branch 18710230169 [(1,5143028907295203393535)] (.branch 18706839623 [(1,573676415104)] .nil .nil) .nil) (.branch 19124076497 [(1,5013261909229567)] (.branch 18857446631 [(1,1295873865059366076415)] .nil .nil) .nil)) (.branch 19276460129 [(1,21194692054195952943103)] (.branch 19274033507 [(1,634656967405061100884)] (.branch 19126419073 [(1,657178755265005092863)] .nil .nil) .nil) (.branch 19321840001 [(1,9708116815009108)] (.branch 19306229413 [(1,1212534173693268)] .nil .nil) .nil))) (.branch 23968935649 [(1,4014338648215095)] (.branch 19595507713 [(1,5386372145654448259071)] (.branch 19591271299 [(1,4806391892020)] (.branch 19439266177 [(1,74517187010)] .nil .nil) .nil) (.branch 21490009729 [(1,5633477110398975)] (.branch 20459037041 [(1,2509641877028)] .nil .nil) .nil)) (.branch 25497222689 [(1,781914829128)] (.branch 24561026561 [(1,808747511406898009428)] (.branch 24325505023 [(2,213969404994495954550783)] .nil .nil) .nil) (.branch 25561186813 [(1,112419288482592222871551)] .nil .nil))))
private def B82 : Prices := (.branch 28281781991 [(1,3887018519166296522751)] (.branch 25765406753 [(1,52819015835274057533)] (.branch 25697972227 [(1,1765951204615700611071)] (.branch 25567904129 [(1,6702472659992575)] (.branch 25564823617 [(1,878400650904187437055)] .nil .nil) .nil) (.branch 25702498433 [(1,197052487985)] (.branch 25699197217 [(1,98513589330)] .nil .nil) .nil)) (.branch 28061964641 [(1,3442267662628)] (.branch 28011927137 [(1,7343158627401727)] (.branch 27992026031 [(1,214605532903)] .nil .nil) .nil) (.branch 28280828161 [(1,74338176879)] (.branch 28280795891 [(1,7413640958050303)] .nil .nil) .nil))) (.branch 32180117471 [(1,1010541502235988)] (.branch 28518145759 [(1,111943228152660)] (.branch 28285807937 [(1,152271393950221)] (.branch 28282892293 [(1,111019779880788)] .nil .nil) .nil) (.branch 29160315841 [(1,7644201835823103)] (.branch 28907086309 [(1,1859091651924153684)] .nil .nil) .nil)) (.branch 32681766937 [(1,8567329111932927)] (.branch 32675883619 [(1,1122734812092056993791)] (.branch 32485210243 [(1,8515802953940991)] .nil .nil) .nil) (.branch 32747983363 [(1,576108615901335947051007)] .nil .nil))))
private def B83 : Prices := (.branch 25564685507 [(1,3135934755524)] B81 B82)
private def B84 : Prices := (.branch 18638962201 [(1,285797420414)] B80 B83)
private def B85 : Prices := (.branch 42069238879 [(1,11028198556696575)] (.branch 38546491721 [(1,309878433455101268)] (.branch 36745172237 [(1,1181589908856591700)] (.branch 34355273761 [(1,75548045951294423171071)] (.branch 34355150881 [(1,138091948979082580)] .nil .nil) .nil) (.branch 37676621473 [(1,1294558856402450776063)] (.branch 37674726301 [(1,2422961913422239060)] .nil .nil) .nil)) (.branch 39187073953 [(1,600868467278)] (.branch 39186380833 [(1,9613725431028)] (.branch 38881230721 [(1,2384715484220)] .nil .nil) .nil) (.branch 41002367011 [(1,2575167327581524)] (.branch 39191276911 [(1,9845684840617300)] .nil .nil) .nil))) (.branch 51135759491 [(1,100362450627668)] (.branch 43353655621 [(1,174261810719708500)] (.branch 43018796851 [(1,708263248088532342100)] (.branch 43006398923 [(1,329715725075)] .nil .nil) .nil) (.branch 48995164417 [(1,187814796930)] (.branch 48994162177 [(1,48079604483028)] .nil .nil) .nil)) (.branch 51539607551 [(1,226673591173344923746303)] (.branch 51404767489 [(1,197051608706)] (.branch 51398296387 [(1,52888979658358740308)] .nil .nil) .nil) (.branch 53912112893 [(1,14132736922222591)] .nil .nil))))
private def B86 : Prices := (.branch 68182084489 [(1,4384971308741776724)] (.branch 58778007683 [(1,8078387863120695525375)] (.branch 56568132977 [(1,433689019489)] (.branch 56558203651 [(1,3468903157260)] (.branch 53920913251 [(1,1852708471867984314367)] .nil .nil) .nil) (.branch 57806746273 [(1,15153691694989311)] (.branch 56572646183 [(1,433723620735)] .nil .nil) .nil)) (.branch 65488065283 [(1,257062485590868)] (.branch 64981840603 [(1,255075384980308)] (.branch 64527449981 [(1,16915483847819263)] .nil .nil) .nil) (.branch 65944418629 [(1,1060265265527608660)] (.branch 65489756221 [(1,257069123086164)] .nil .nil) .nil))) (.branch 76504060289 [(1,20055080380399615)] (.branch 74118877057 [(1,4545957792828)] (.branch 68718952447 [(1,302229149056250033471487)] (.branch 68706353251 [(1,4524736950353846949204)] .nil .nil) .nil) (.branch 75353099203 [(1,2589112773833029320703)] (.branch 74700938113 [(1,20533637515254716956671)] .nil .nil) .nil)) (.branch 77757089281 [(1,80012245587115464020)] (.branch 77225373349 [(1,1184122391350)] (.branch 77107200257 [(1,591155201969)] .nil .nil) .nil) (.branch 78372612163 [(1,78755488497620308)] .nil .nil))))
private def B87 : Prices := (.branch 53918666257 [(1,3307011530428)] B85 B86)
private def B88 : Prices := (.branch 102260314691 [(1,12543931935428)] (.branch 86037753727 [(1,756796085204515045769215)] (.branch 86018040421 [(1,5402391701321044)] (.branch 85365587687 [(1,7180465432871)] (.branch 85356451969 [(1,5235195720764)] .nil .nil) .nil) (.branch 86037081023 [(1,10553881938820)] (.branch 86028549863 [(1,42211341799444)] .nil .nil) .nil)) (.branch 97474668097 [(1,373652894370)] (.branch 87941001569 [(1,3021629805730717499391)] (.branch 87257172449 [(1,42814185948308)] .nil .nil) .nil) (.branch 98231367683 [(1,197422521315841364)] (.branch 97991511713 [(1,769298694621524)] .nil .nil) .nil))) (.branch 107830368001 [(1,413349744002)] (.branch 102809436931 [(1,1576411366274)] (.branch 102273189377 [(1,2150659068040)] (.branch 102260891713 [(1,26807079197212671)] .nil .nil) .nil) (.branch 107824288769 [(1,28265490355060735)] (.branch 103062235169 [(1,13574567171441158346068)] .nil .nil) .nil)) (.branch 112247850373 [(1,440610228664148)] (.branch 112047802241 [(1,3849933169710164082687)] (.branch 107838238213 [(1,26456314441588)] .nil .nil) .nil) (.branch 112247886551 [(1,29425109972025343)] .nil .nil))))
private def B89 : Prices := (.branch 130996502467 [(1,32909116011763028)] (.branch 129035548721 [(1,253253770289748)] (.branch 115627827841 [(1,7945883825353812606975)] (.branch 113145202727 [(1,29660336023666687)] (.branch 113043951233 [(1,29633793552023551)] .nil .nil) .nil) (.branch 117573793793 [(1,4039804793660662349823)] (.branch 117255995009 [(1,891003482149435937712)] .nil .nil) .nil)) (.branch 130980487171 [(1,2008367469954)] (.branch 130979749921 [(1,2008356165454)] (.branch 129035625473 [(1,64833003757655380)] .nil .nil) .nil) (.branch 130991277601 [(1,4500826026860418695167)] .nil .nil))) (.branch 149401866883 [(1,2114611038958)] (.branch 137437872127 [(1,2157957842890068)] (.branch 137421905953 [(1,2209492124334118228)] (.branch 137421389857 [(1,526781994450)] .nil .nil) .nil) (.branch 143771569153 [(1,144473941192168788)] (.branch 143758198091 [(1,1102146185363)] .nil .nil) .nil)) (.branch 154191063041 [(1,5297964584772554457087)] (.branch 153282111491 [(1,40181985834696703)] (.branch 150859572767 [(1,19404361224510854484)] .nil .nil) .nil) (.branch 154422765061 [(1,9471262923740)] .nil .nil))))
private def B90 : Prices := (.branch 112261595009 [(1,55083022617748)] B88 B89)
private def B91 : Prices := (.branch 78382479361 [(1,216042250697613544)] B87 B90)
private def B92 : Prices := (.branch 32971840129 [(1,2022272861244)] B84 B91)
private def B93 : Prices := (.branch 9428720927 [(1,793090125972)] B77 B92)
private def B94 : Prices := (.branch 196462766081 [(1,385590922228308)] (.branch 172025579311 [(1,45095473462902783)] (.branch 163989447217 [(1,42988849651253247)] (.branch 156766306231 [(2,165184444188457797244244),(1,412071433520)] (.branch 156765857719 [(1,9845731949327700)] .nil .nil) .nil) (.branch 169276335247 [(1,11632581181961553313791)] (.branch 169272949009 [(1,41528296823540)] .nil .nil) .nil)) (.branch 176207674369 [(1,675462751746)] (.branch 172054510519 [(1,45103057605492735)] (.branch 172054502401 [(1,2638169036814)] .nil .nil) .nil) (.branch 195983023043 [(1,51375773592584191)] (.branch 194437299841 [(1,133979788020450215)] .nil .nil) .nil))) (.branch 205596450817 [(1,3228138406427988)] (.branch 196487563277 [(1,1506404651789)] (.branch 196464258311 [(1,6169501615654228)] (.branch 196462828391 [(1,6169456712353108)] .nil .nil) .nil) (.branch 205594067971 [(1,3152442375554)] (.branch 204512958719 [(1,100347691744788)] .nil .nil) .nil)) (.branch 206099705857 [(1,226609023070984871084031)] (.branch 205621428223 [(1,3051706448349717109)] (.branch 205619987081 [(1,423166994960151303508)] .nil .nil) .nil) (.branch 206132215841 [(1,1580346988113)] .nil .nil))))
private def B95 : Prices := (.branch 261991981057 [(1,257101464077268)] (.branch 257440939487 [(1,1973713869399)] (.branch 234511981441 [(1,14383401528380)] (.branch 232689748609 [(1,228346206634964)] (.branch 224523189991 [(1,14101253788448084)] .nil .nil) .nil) (.branch 257413552001 [(1,67479418175750143)] (.branch 235111180289 [(1,8078358642121718628351)] .nil .nil) .nil)) (.branch 261944983561 [(1,688541099644)] (.branch 259946184577 [(1,8931682891825556750335)] (.branch 259928896219 [(1,68138800570433535)] .nil .nil) .nil) (.branch 261961015297 [(1,2304233458744464848715775)] (.branch 261959000131 [(1,16066818674700)] .nil .nil) .nil))) (.branch 274842517603 [(1,276185214915663188)] (.branch 272730423169 [(1,12027441833530000295)] (.branch 272729642881 [(1,66909672386804)] (.branch 272695042303 [(1,4181323981978)] .nil .nil) .nil) (.branch 274842181897 [(1,16856987156348)] (.branch 274827034723 [(1,604351040610274006532095)] .nil .nil) .nil)) (.branch 287577693803 [(1,75386766964293631)] (.branch 287525585923 [(1,70539610413108)] (.branch 274842779647 [(1,151096416016076726337535)] .nil .nil) .nil) (.branch 296475601921 [(1,297923984061584724)] .nil .nil))))
private def B96 : Prices := (.branch 206158430111 [(1,113336795535545171181567)] B94 B95)
private def B97 : Prices := (.branch 338524033537 [(1,11631597223611377647615)] (.branch 308382119939 [(1,10595928958473236119551)] (.branch 305969684221 [(1,804263169951)] (.branch 301719069383 [(1,82935906277090553495551)] (.branch 298803780481 [(1,293226109912020)] .nil .nil) .nil) (.branch 308381935649 [(1,2421003782801748)] (.branch 306771781633 [(1,80418381924401151)] .nil .nil) .nil)) (.branch 313494331393 [(1,315025855699965268)] (.branch 313491794179 [(1,78755826522707284)] (.branch 313441645441 [(1,76897683681524)] .nil .nil) .nil) (.branch 327973314661 [(1,20115696632540)] (.branch 313496582281 [(1,4922314337254740)] .nil .nil) .nil))) (.branch 408752324611 [(1,100280570304564)] (.branch 351764300417 [(1,43149754184484)] (.branch 338552664031 [(1,1297785212117)] (.branch 338548741381 [(1,85050666208056660)] .nil .nil) .nil) (.branch 392928360467 [(1,3012450763579)] (.branch 389904762433 [(1,102211194043236351)] .nil .nil) .nil)) (.branch 411167801347 [(1,403492669055188)] (.branch 409045688321 [(1,14054702831268033200127)] (.branch 408979111873 [(1,107211420302835711)] .nil .nil) .nil) (.branch 411192647713 [(1,226055548708221976838143)] .nil .nil))))
private def B98 : Prices := (.branch 516142505951 [(1,1062223941918868723028)] (.branch 466574760833 [(1,122309774103805951)] (.branch 412315549697 [(1,113336435301176173395967)] (.branch 412246600193 [(1,202275665161364)] (.branch 411239870369 [(1,107804064578011135)] .nil .nil) .nil) (.branch 462455072899 [(1,7261161251278164)] (.branch 448252300673 [(1,37704422090893)] .nil .nil) .nil)) (.branch 469023953539 [(1,30164178681174775124)] (.branch 469023673249 [(1,122951741800185855)] (.branch 466611869761 [(1,16032661764391250690047)] .nil .nil) .nil) (.branch 514882187231 [(1,3947430102103)] (.branch 512128162277 [(1,281545434667557874302975)] .nil .nil) .nil))) (.branch 549684503041 [(1,92472638683010)] (.branch 523890049027 [(1,18000725018166412967935)] (.branch 519763610491 [(1,32643926811424084)] (.branch 516184672513 [(1,7914831645198)] .nil .nil) .nil) (.branch 549650809627 [(1,18885858012543095668735)] (.branch 523968202273 [(1,18003410343251582910463)] .nil .nil) .nil)) (.branch 588433421011 [(1,36956757151069524)] (.branch 587933045027 [(1,154123120155557887)] (.branch 575156518631 [(1,70552532952068)] .nil .nil) .nil) (.branch 603441178343 [(1,20734081008343107764223)] .nil .nil))))
private def B99 : Prices := (.branch 411192893443 [(1,904222735198872494145535)] B97 B98)
private def B100 : Prices := (.branch 296479847809 [(1,779318457096)] B96 B99)
private def B101 : Prices := (.branch 822483883649 [(1,28260331054076193144831)] (.branch 688102366387 [(1,94572069117835989745663)] (.branch 626950389763 [(1,2460989263283028)] (.branch 621985774369 [(1,2384278801746)] (.branch 616846687361 [(1,21194690790891452366847)] .nil .nil) .nil) (.branch 656037883871 [(1,80473980421508)] (.branch 626993323393 [(1,10080902316408788308)] .nil .nil) .nil)) (.branch 818041438211 [(1,28107689791112397979647)] (.branch 783932194433 [(1,24040587295944)] (.branch 783907063297 [(1,196934177650890068)] .nil .nil) .nil) (.branch 822335586313 [(1,826352969764001108)] (.branch 822335094883 [(1,3384739741422394365268)] .nil .nil) .nil))) (.branch 937876192081 [(1,15079328478475408724)] (.branch 824633720831 [(1,58028439341431831641718783)] (.branch 824482725887 [(1,1618184763340884)] (.branch 822486236801 [(1,105792557597421032788)] .nil .nil) .nil) (.branch 933025445321 [(1,114451121292708)] (.branch 930709961593 [(1,210770009763829)] .nil .nil) .nil)) (.branch 1029763738559 [(1,129349309709555028)] (.branch 1029643609957 [(1,35378285050405559730175)] (.branch 940561965121 [(1,10126681326870760)] .nil .nil) .nil) (.branch 1029764353949 [(1,35382433782380187615231)] .nil .nil))))
private def B102 : Prices := (.branch 1632121126529 [(1,800827432750228)] (.branch 1376593604063 [(1,10553884297815)] (.branch 1197457014503 [(1,9857490871674350163284)] (.branch 1099373740291 [(1,17261633554222420)] (.branch 1047930189577 [(1,36006607141794360590335)] .nil .nil) .nil) (.branch 1244262549889 [(1,85505071350573174882303)] (.branch 1224071987521 [(1,78723327181058299220)] .nil .nil) .nil)) (.branch 1567814095363 [(1,384637058062388)] (.branch 1567813158433 [(1,403320946768980825428)] (.branch 1559573675393 [(1,48974772270474580)] .nil .nil) .nil) (.branch 1571509312123 [(1,385543617907508)] (.branch 1567848104707 [(1,393876891328632148)] .nil .nil) .nil))) (.branch 1810190520577 [(1,1776400297526228)] (.branch 1636345339969 [(1,411084858100798804)] (.branch 1636115160961 [(1,105222920249216947540)] (.branch 1636112556541 [(1,428897090021883903)] .nil .nil) .nil) (.branch 1649061658883 [(1,207139734346732884)] (.branch 1644952461601 [(1,113040272416815852814335)] .nil .nil) .nil)) (.branch 2095687917601 [(1,526481512910280020)] (.branch 2064654020621 [(1,70940971968976836886527)] (.branch 1866395011457 [(1,156990483249410)] .nil .nil) .nil) (.branch 2095860910081 [(1,8034133488642)] .nil .nil))))
private def B103 : Prices := (.branch 1047746551297 [(1,36000297378539211063295)] B101 B102)
private def B104 : Prices := (.branch 3620377588483 [(1,949060262555287551)] (.branch 2792384736961 [(1,701506616798991700)] (.branch 2454170395133 [(1,308269979446252884)] (.branch 2411624135581 [(1,1325804389448277114748927)] (.branch 2351766225217 [(1,144241661813308)] .nil .nil) .nil) (.branch 2752905728459 [(1,19949672528205035)] (.branch 2467031847169 [(1,84766568814250601480191)] .nil .nil) .nil)) (.branch 3289308895489 [(1,8646183382427)] (.branch 3143431622657 [(1,24099642440369)] (.branch 3143339786351 [(1,824007664953196543)] .nil .nil) .nil) (.branch 3297972795401 [(1,113317482394759953645567)] (.branch 3289885411849 [(1,862423721403744255)] .nil .nil) .nil))) (.branch 4934111075969 [(1,1293447613898817535)] (.branch 4191119982691 [(1,11281058037981533)] (.branch 4118574733969 [(1,252605917016764)] (.branch 3700090270369 [(1,159349990487278971)] .nil .nil) .nil) (.branch 4743610099201 [(1,1243508925844946943)] (.branch 4397476016137 [(1,1104739788075291988)] .nil .nil) .nil)) (.branch 5015066460163 [(1,19685807544959828)] (.branch 4946983912967 [(1,159076850508047406420)] (.branch 4934311862657 [(1,169541664627013269323775)] .nil .nil) .nil) (.branch 5015946577801 [(1,76911180859614)] .nil .nil))))
private def B105 : Prices := (.branch 9579620498353 [(1,2511240035920248831)] (.branch 6596241917459 [(1,1729165241210372095)] (.branch 6544585482691 [(1,401401242938380)] (.branch 6287601650093 [(1,192819783936184)] (.branch 5505744068641 [(1,1443297773129826303)] .nil .nil) .nil) (.branch 6596214028301 [(1,12946169399545428)] (.branch 6545483595841 [(1,1605825308846324)] .nil .nil) .nil)) (.branch 8383758598147 [(1,8227261770981588)] (.branch 8258740804481 [(1,259346484569515348)] (.branch 7240430903297 [(1,1898035518713888767)] .nil .nil) .nil) (.branch 9202486225921 [(1,2412376549207834623)] (.branch 8794949812513 [(1,302192174517637332598783)] .nil .nil) .nil))) (.branch 13082444906497 [(1,3429484437568749567)] (.branch 11011488669697 [(1,2886595685829050367)] (.branch 10031890623649 [(1,630056234581816660)] (.branch 9868629434441 [(1,339083525418136568332287)] .nil .nil) .nil) (.branch 12572925067277 [(1,3295916868836261887)] (.branch 11012748811991 [(1,1416518369389292377428)] .nil .nil) .nil)) (.branch 13191966363649 [(1,453272512814435985784831)] (.branch 13191954300929 [(1,453272098342532779343871)] (.branch 13159754170369 [(1,50445724319746)] .nil .nil) .nil) (.branch 13191992043521 [(1,453273395168119229513727)] .nil .nil))))
private def B106 : Prices := (.branch 5162380332001 [(1,316625993696060)] B104 B105)
private def B107 : Prices := (.branch 2198745383689 [(1,23673074869322663)] B103 B106)
private def B108 : Prices := (.branch 603442904807 [(1,77618038341710992724)] B100 B107)
private def B109 : Prices := (.branch 20063939713921 [(1,307647075613454)] (.branch 17592013553929 [(1,17263629300922324)] (.branch 16767519817729 [(1,4113631528616180)] (.branch 15045278527561 [(1,10124182853746189)] (.branch 15008540909641 [(1,3934398948216930303)] .nil .nil) .nil) (.branch 17590038552577 [(1,1208778245099158264348671)] (.branch 17588930746369 [(1,269696938110990)] .nil .nil) .nil)) (.branch 19123154116681 [(1,657066572220101304516607)] (.branch 18974440490497 [(1,4974035727940845567)] (.branch 18813718943783 [(1,6154176507833015)] .nil .nil) .nil) (.branch 20063882310529 [(1,843829564602818)] (.branch 19736054055131 [(1,5173688154228260863)] .nil .nil) .nil))) (.branch 26319507816451 [(1,26448087385303635284)] (.branch 26177859217409 [(1,6862368726688464895)] (.branch 26174662643839 [(1,273984735372309389)] (.branch 22023266306449 [(1,5773267122637766655)] .nil .nil) .nil) (.branch 26319492087841 [(1,103312779608805204)] (.branch 26182070173697 [(1,3211667274640164)] .nil .nil) .nil)) (.branch 28963111947089 [(1,7592506018257698815)] (.branch 26383915426081 [(1,1618213479466300)] (.branch 26383412893697 [(1,6916253389605306367)] .nil .nil) .nil) (.branch 29860335247433 [(1,3662867790351780)] .nil .nil))))
private def B110 : Prices := (.branch 39814380379009 [(1,10242275046046869837140)] (.branch 34903034965921 [(1,8562877911639284)] (.branch 33269048942719 [(1,127531354280421)] (.branch 30017228570881 [(1,5170949612261590395)] (.branch 30017081221339 [(1,460261912060530)] .nil .nil) .nil) (.branch 33533766035233 [(1,514184412540238)] (.branch 33530956743433 [(1,2105922915256890708)] .nil .nil) .nil)) (.branch 35179957592419 [(1,134856504104271)] (.branch 35177929621507 [(1,77357085319865458296356863)] (.branch 35177828976643 [(1,8630294042269748)] .nil .nil) .nil) (.branch 39479263232033 [(1,10349251980698058751)] (.branch 37720829199491 [(1,4271158506280826)] .nil .nil) .nil))) (.branch 52761449214211 [(1,13831097342810128383)] (.branch 52363047757921 [(1,200725016405362)] (.branch 52221497467261 [(1,13119154222388598100)] (.branch 39816399223201 [(1,10437630157966802943)] .nil .nil) .nil) (.branch 52638179825929 [(1,13541205729392282916180)] (.branch 52632616108291 [(1,807033446993794)] .nil .nil) .nil)) (.branch 57914017345817 [(1,15181812163101851647)] (.branch 55214935502863 [(1,846629011043898)] (.branch 54774721142269 [(1,14358864499118964735)] .nil .nil) .nil) (.branch 59569180821889 [(1,15615703337373270015)] .nil .nil))))
private def B111 : Prices := (.branch 30017063283049 [(1,7364186192108020)] B109 B110)
private def B112 : Prices := (.branch 105265230119689 [(1,6456267447340924)] (.branch 78329034924541 [(1,76866892939282900)] (.branch 70359497903131 [(1,4418951718972110164)] (.branch 69806204108803 [(1,2398522909641677685653503)] (.branch 67068061779457 [(1,2304441055591003037106175)] .nil .nil) .nil) (.branch 75245211654397 [(1,1181450149922905428)] (.branch 73611045298457 [(1,19296693858718711807)] .nil .nil) .nil)) (.branch 78948610408849 [(1,20695904527017312255)] (.branch 78945772503811 [(1,4842007380233740)] (.branch 78340179451969 [(1,20536408002256961535)] .nil .nil) .nil) (.branch 104725474419529 [(1,27453154766233010175)] (.branch 103203887843611 [(1,1582459613602034)] .nil .nil) .nil))) (.branch 159236709407491 [(1,2441629544248194)] (.branch 134119493769727 [(1,35158620574771314687)] (.branch 131104776900049 [(1,34368330635686445055)] (.branch 120361558301057 [(1,31552060339272286207)] .nil .nil) .nil) (.branch 156658066728439 [(1,614935131264699220)] (.branch 154342416427369 [(1,591645929638246)] .nil .nil) .nil)) (.branch 199637592998083 [(1,52333797178889469951)] (.branch 180095136487681 [(1,2827733769705241940)] (.branch 160511211110401 [(1,42077050925324959743)] .nil .nil) .nil) (.branch 209455462582369 [(1,3211650426262990)] .nil .nil))))
private def B113 : Prices := (.branch 588852382417921 [(1,154364118936563482623)] (.branch 440569850833921 [(1,115492742977007386623)] (.branch 402355666038787 [(1,105475123718071779327)] (.branch 401373192454147 [(1,100833508572587414868)] (.branch 314132662685761 [(1,82347992727096131583)] .nil .nil) .nil) (.branch 422142898475041 [(1,1109632761705820)] (.branch 421112108351521 [(1,110392012531701121023)] .nil .nil) .nil)) (.branch 536560602185761 [(1,140656142499384131583)] (.branch 536463310342147 [(1,526449328549093588)] (.branch 477815228802529 [(1,117224002799553780)] .nil .nil) .nil) (.branch 562944400171561 [(1,19342622305625530274152447)] (.branch 562845750335521 [(1,8837428741268127060)] .nil .nil) .nil))) (.branch 798424347484573 [(1,209302152146995904511)] (.branch 641966775828739 [(1,168287738482848956415)] (.branch 631566569115649 [(1,2421005181609986)] (.branch 626731212243139 [(1,153758057403650100)] .nil .nil) .nil) (.branch 704744479800241 [(1,43224328094414780)] (.branch 694968182988077 [(1,182181739361226457087)] .nil .nil) .nil)) (.branch 802746510409729 [(1,210435181224847998975)] (.branch 802746368917513 [(1,210435144133512527871)] (.branch 802745889194083 [(1,210435018376893693951)] .nil .nil) .nil) (.branch 804711457886209 [(1,210950280416122372095)] .nil .nil))))
private def B114 : Prices := (.branch 268280259149923 [(1,70328060254597414911)] B112 B113)
private def B115 : Prices := (.branch 60191683998113 [(1,15778888810001334271)] B111 B114)
private def B116 : Prices := (.branch 1253264935296961 [(1,307467664126187764)] (.branch 876538467331073 [(1,430088207970446484)] (.branch 842223696610369 [(1,3228524170339746)] (.branch 842219221745929 [(1,566741346016003421)] (.branch 842071632058369 [(1,220744025914309083135)] .nil .nil) .nil) (.branch 844270311292931 [(1,5974836049149972)] (.branch 842224199925859 [(1,220784020665364381695)] .nil .nil) .nil)) (.branch 1072926788425729 [(1,281261320025074302975)] (.branch 955457327302081 [(1,3662586421324642)] (.branch 881139157543969 [(1,864691226603148244)] .nil .nil) .nil) (.branch 1226193835084177 [(1,4700409701156010)] (.branch 1125684824561929 [(1,4315125160820726)] .nil .nil) .nil))) (.branch 1409233604354449 [(1,369422133979892678655)] (.branch 1263132358217761 [(1,331122568912636739583)] (.branch 1256537167630337 [(1,616540903583952020)] (.branch 1253468950429697 [(1,328589364541442490367)] .nil .nil) .nil) (.branch 1386541557887693 [(1,363473550150911393791)] (.branch 1263133113069571 [(1,54398740258769437607)] .nil .nil) .nil)) (.branch 1605492988837891 [(1,25208380582073339220)] (.branch 1605492029390881 [(1,420870102552643108863)] (.branch 1597109276901377 [(1,50153490252774974804)] .nil .nil) .nil) (.branch 1670985919573921 [(1,438038932900785946623)] .nil .nil))))
private def B117 : Prices := (.branch 4503043427008771 [(1,1180445816129787265023)] (.branch 2506528322754529 [(1,657071360640163250175)] (.branch 1688571644231713 [(1,442648925105478172671)] (.branch 1684143230568451 [(1,441488043034136018943)] (.branch 1684142224119841 [(1,6455878525792722)] .nil .nil) .nil) (.branch 2408134971226367 [(1,1181591559215070740)] (.branch 1688847711993857 [(1,442721294612917649407)] .nil .nil) .nil)) (.branch 3219362262287683 [(1,843936500885142372351)] (.branch 2506937850920963 [(1,657178715991824924671)] (.branch 2506936352768033 [(1,657178323260023242751)] .nil .nil) .nil) (.branch 4292484398056513 [(1,1125249030044126543871)] (.branch 3377147815657729 [(1,885299036987779710975)] .nil .nil) .nil))) (.branch 6421971455770657 [(1,1683481285301543108607)] (.branch 4816478464507943 [(1,1262610930599970209791)] (.branch 4815692193561211 [(1,73840613634605234)] (.branch 4815692186472571 [(1,18903197062633665364)] .nil .nil) .nil) (.branch 6420908336802301 [(1,98453927830968614)] (.branch 5096776108638241 [(1,1336089276222863048703)] .nil .nil) .nil)) (.branch 7684488582758401 [(1,1885261198970061044)] (.branch 6754147225967041 [(1,1770559170403903995903)] (.branch 6701529810625021 [(1,1644108646873338484)] .nil .nil) .nil) (.branch 7704103254084103 [(1,118129583229289578)] .nil .nil))))
private def B118 : Prices := (.branch 1675348815517697 [(1,51377363675876040)] B116 B117)
private def B119 : Prices := (.branch 34339940700258307 [(1,9002009414928513630207)] (.branch 11526082939856167 [(1,3021493486185655042047)] (.branch 10270855804262401 [(1,2692443223952562847743)] (.branch 10106681698695649 [(1,2649405967222872211455)] (.branch 9631384195264369 [(1,2524809578483382747135)] .nil .nil) .nil) (.branch 10985950866323327 [(1,2879901103901462233087)] (.branch 10272655974629641 [(1,39378514569413622)] .nil .nil) .nil)) (.branch 15368976859365379 [(1,4028885069821477912575)] (.branch 15368967674822689 [(1,4028882662148718985215)] (.branch 15288721713037313 [(1,4007846664742453379071)] .nil .nil) .nil) (.branch 30816431588677993 [(1,8078342642382403796991)] (.branch 20381229787951009 [(1,312512190081915470)] .nil .nil) .nil))) (.branch 54034397262778369 [(1,848412082888637431124)] (.branch 42994098725388289 [(1,659242847122620430)] (.branch 36028726135226401 [(1,138110116851701202)] (.branch 35742683486559169 [(1,140301946912573591380)] .nil .nil) .nil) (.branch 53902455867506689 [(1,14130205390931673481215)] (.branch 44374774766501891 [(1,87092891275054378068)] .nil .nil) .nil)) (.branch 71494503441104929 [(1,274062263190902226)] (.branch 68679892137934849 [(1,263272919862083586)] (.branch 58743936425693257 [(1,15399370470376933163007)] .nil .nil) .nil) (.branch 72044397717362689 [(1,18886006595220324745215)] .nil .nil))))
private def B120 : Prices := (.branch 213925367512170499 [(1,839728375941106598740)] (.branch 107804909587529731 [(1,28260410218913393803263)] (.branch 107224509182255041 [(1,379409801721825528)] (.branch 92208662149896553 [(1,24171947530622481989631)] (.branch 90207470806305169 [(1,345795304757503146)] .nil .nil) .nil) (.branch 107804845163020321 [(1,28260393330414799028223)] (.branch 107241963929337857 [(1,28112837392292343185407)] .nil .nil) .nil)) (.branch 136286660992696321 [(1,35726730459269384372223)] (.branch 134973273250201609 [(1,1223120635470853517)] (.branch 121260706515653123 [(1,31787766648839372275711)] .nil .nil) .nil) (.branch 213925239669784609 [(1,575813399394601955560)] .nil .nil))) (.branch 10044979894862094337 [(1,157719577655861363883348)] (.branch 731932296619746367 [(1,191871659965086791630847)] (.branch 657455174398279681 [(1,165166765519235019167060)] (.branch 274578299680718881 [(1,71979053791502370340863)] .nil .nil) .nil) (.branch 9151314436407951361 [(1,2245122475065417400564)] (.branch 8722346301517725823 [(1,2139882292639015401908)] .nil .nil) .nil)) (.branch 110680464388570218497 [(1,54307214526658453875860)] (.branch 35146091473485692929 [(1,134726683981695156226)] (.branch 13835030842352599073 [(1,3626770325137679731392511)] .nil .nil) .nil) (.branch 1770887430249335750657 [(1,464227514515281871020228607)] .nil .nil))))
private def B121 : Prices := (.branch 72057024921207049 [(1,17677990114002796020)] B119 B120)
private def B122 : Prices := (.branch 8583123121434013 [(1,131607887861988198)] B118 B121)
private def B123 : Prices := (.branch 837689830676449 [(1,3211144350926386)] B115 B122)
private def B124 : Prices := (.branch 13194096803873 [(1,1618475874608420)] B108 B123)
private def B125 : Prices := (.branch 156749220769 [(1,2461171765034324)] B93 B124)
private def B126 : Prices := (.branch 1204813031 [(1,2479511437846074708)] B62 B125)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C0 : B0.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C1 : B1.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C2 : B2.valid=true := branch_valid (by decide +kernel) C0 C1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C3 : B3.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C4 : B4.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C5 : B5.valid=true := branch_valid (by decide +kernel) C3 C4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C6 : B6.valid=true := branch_valid (by decide +kernel) C2 C5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C7 : B7.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C8 : B8.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C9 : B9.valid=true := branch_valid (by decide +kernel) C7 C8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C10 : B10.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C11 : B11.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C12 : B12.valid=true := branch_valid (by decide +kernel) C10 C11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C13 : B13.valid=true := branch_valid (by decide +kernel) C9 C12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C14 : B14.valid=true := branch_valid (by decide +kernel) C6 C13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C15 : B15.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C16 : B16.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C17 : B17.valid=true := branch_valid (by decide +kernel) C15 C16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C18 : B18.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C19 : B19.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C20 : B20.valid=true := branch_valid (by decide +kernel) C18 C19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C21 : B21.valid=true := branch_valid (by decide +kernel) C17 C20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C22 : B22.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C23 : B23.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C24 : B24.valid=true := branch_valid (by decide +kernel) C22 C23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C25 : B25.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C26 : B26.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C27 : B27.valid=true := branch_valid (by decide +kernel) C25 C26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C28 : B28.valid=true := branch_valid (by decide +kernel) C24 C27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C29 : B29.valid=true := branch_valid (by decide +kernel) C21 C28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C30 : B30.valid=true := branch_valid (by decide +kernel) C14 C29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C31 : B31.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C32 : B32.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C33 : B33.valid=true := branch_valid (by decide +kernel) C31 C32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C34 : B34.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C35 : B35.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C36 : B36.valid=true := branch_valid (by decide +kernel) C34 C35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C37 : B37.valid=true := branch_valid (by decide +kernel) C33 C36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C38 : B38.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C39 : B39.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C40 : B40.valid=true := branch_valid (by decide +kernel) C38 C39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C41 : B41.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C42 : B42.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C43 : B43.valid=true := branch_valid (by decide +kernel) C41 C42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C44 : B44.valid=true := branch_valid (by decide +kernel) C40 C43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C45 : B45.valid=true := branch_valid (by decide +kernel) C37 C44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C46 : B46.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C47 : B47.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C48 : B48.valid=true := branch_valid (by decide +kernel) C46 C47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C49 : B49.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C50 : B50.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C51 : B51.valid=true := branch_valid (by decide +kernel) C49 C50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C52 : B52.valid=true := branch_valid (by decide +kernel) C48 C51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C53 : B53.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C54 : B54.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C55 : B55.valid=true := branch_valid (by decide +kernel) C53 C54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C56 : B56.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C57 : B57.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C58 : B58.valid=true := branch_valid (by decide +kernel) C56 C57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C59 : B59.valid=true := branch_valid (by decide +kernel) C55 C58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C60 : B60.valid=true := branch_valid (by decide +kernel) C52 C59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C61 : B61.valid=true := branch_valid (by decide +kernel) C45 C60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C62 : B62.valid=true := branch_valid (by decide +kernel) C30 C61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C63 : B63.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C64 : B64.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C65 : B65.valid=true := branch_valid (by decide +kernel) C63 C64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C66 : B66.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C67 : B67.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C68 : B68.valid=true := branch_valid (by decide +kernel) C66 C67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C69 : B69.valid=true := branch_valid (by decide +kernel) C65 C68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C70 : B70.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C71 : B71.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C72 : B72.valid=true := branch_valid (by decide +kernel) C70 C71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C73 : B73.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C74 : B74.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C75 : B75.valid=true := branch_valid (by decide +kernel) C73 C74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C76 : B76.valid=true := branch_valid (by decide +kernel) C72 C75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C77 : B77.valid=true := branch_valid (by decide +kernel) C69 C76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C78 : B78.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C79 : B79.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C80 : B80.valid=true := branch_valid (by decide +kernel) C78 C79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C81 : B81.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C82 : B82.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C83 : B83.valid=true := branch_valid (by decide +kernel) C81 C82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C84 : B84.valid=true := branch_valid (by decide +kernel) C80 C83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C85 : B85.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C86 : B86.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C87 : B87.valid=true := branch_valid (by decide +kernel) C85 C86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C88 : B88.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C89 : B89.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C90 : B90.valid=true := branch_valid (by decide +kernel) C88 C89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C91 : B91.valid=true := branch_valid (by decide +kernel) C87 C90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C92 : B92.valid=true := branch_valid (by decide +kernel) C84 C91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C93 : B93.valid=true := branch_valid (by decide +kernel) C77 C92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C94 : B94.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C95 : B95.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C96 : B96.valid=true := branch_valid (by decide +kernel) C94 C95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C97 : B97.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C98 : B98.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C99 : B99.valid=true := branch_valid (by decide +kernel) C97 C98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C100 : B100.valid=true := branch_valid (by decide +kernel) C96 C99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C101 : B101.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C102 : B102.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C103 : B103.valid=true := branch_valid (by decide +kernel) C101 C102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C104 : B104.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C105 : B105.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C106 : B106.valid=true := branch_valid (by decide +kernel) C104 C105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C107 : B107.valid=true := branch_valid (by decide +kernel) C103 C106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C108 : B108.valid=true := branch_valid (by decide +kernel) C100 C107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C109 : B109.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C110 : B110.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C111 : B111.valid=true := branch_valid (by decide +kernel) C109 C110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C112 : B112.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C113 : B113.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C114 : B114.valid=true := branch_valid (by decide +kernel) C112 C113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C115 : B115.valid=true := branch_valid (by decide +kernel) C111 C114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C116 : B116.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C117 : B117.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C118 : B118.valid=true := branch_valid (by decide +kernel) C116 C117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C119 : B119.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C120 : B120.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C121 : B121.valid=true := branch_valid (by decide +kernel) C119 C120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C122 : B122.valid=true := branch_valid (by decide +kernel) C118 C121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C123 : B123.valid=true := branch_valid (by decide +kernel) C115 C122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C124 : B124.valid=true := branch_valid (by decide +kernel) C108 C123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C125 : B125.valid=true := branch_valid (by decide +kernel) C93 C124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C126 : B126.valid=true := branch_valid (by decide +kernel) C62 C125
def table := B126
theorem valid : table.valid=true := C126
end PP77DyadicPrices


namespace PP77ZeroBudget
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenPartitionBridge
open OMA.ElevenReplaySound OMA.ElevenParentRapid OMA.ElevenReplayCap PP77DyadicGroups
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def initial (side : Bool) (s : Node) (x d : Nat) := PP77DyadicPrices.value PP77DyadicPrices.table side s x d (2^180)
def ordered (side : Bool) (s : Node) (x : Nat) :=
  s.openPrimes.insertionSort (fun a b=>initial side s x a ≤ initial side s x b)
def weights (side : Bool) (s : Node) (x : Nat) :=
  limits (PP77DyadicPrices.value PP77DyadicPrices.table side s x) x (initial side s x) (ordered side s x)
def upper (side : Bool) (s : Node) (x : Nat) :=
  (weights side s x).foldl (fun v u=>includePath v u.2) (PP77RootHeight.tail s x)
def kills (side : Bool) (s : Node) (x : Nat) :=
  let v:=upper side s x
  decide (2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold))

theorem limits_two {row : Nat→Nat→Nat} {x : Nat} {seed : Nat→Nat} (xs : List Nat)
    {u : Nat×Nat} (h : u∈limits row x seed xs) : 2≤u.2 := by
  induction xs with
  | nil => simp [limits] at h
  | cons r rs ih =>
    rcases List.mem_cons.mp h with e|t
    · subst u; exact le_max_left _ _
    · exact ih t

theorem upper_sound {a s S x} {side : Bool} (st : Realizes side a s S)
    (empty : s.parts=[]) (least : ∀p∈S,x≤p) :
    (∏p∈S,AW p) ≤ val (upper side s x) := by
  let os:=ordered side s x
  let P:=weights side s x
  let F:=fun r=>max 2 ((P.lookup r).getD 2)
  have perm : os.Perm s.openPrimes := List.perm_insertionSort _ _
  have key : P.map Prod.fst=os := keys _ _ _ _
  have nd := perm.nodup_iff.mpr st.nodup
  have initialBound := grouped st empty least os perm (PP77DyadicPrices.value PP77DyadicPrices.table side s x) (initial side s x)
    (PP77DyadicPrices.value_le PP77DyadicPrices.table side s x) (fun _ hp=>PP77DyadicPrices.value_good PP77DyadicPrices.table PP77DyadicPrices.valid st least hp)
  change (∏p∈S,AW p) ≤ (∏r∈s.openPrimes.toFinset,BW (F r))*val (PP77RootHeight.tail s x) at initialBound
  have vals (u) (h : u∈P) : F u.1=u.2 := by
    have eq := lookup_of_member (P:=P) (key ▸ nd) (show (u.1,u.2)∈P from h)
    simp [F,eq,max_eq_right (limits_two os h)]
  have mp : P.map (fun u=>BW u.2)=os.map (fun r=>BW (F r)) := by
    rw [←key,List.map_map]
    apply List.map_congr_left
    intro p h
    simp [vals p h]
  have same : os.toFinset=s.openPrimes.toFinset := by
    ext r
    simpa only [List.mem_toFinset] using perm.mem_iff (a:=r)
  unfold upper
  rw [rapid_fold_factor P _ (fun u=>BW u.2) (fun v u h=>rapid_inc_val v (by have := limits_two os h; omega)),mp,
    ←List.prod_toFinset (fun r=>BW (F r)) nd,same,mul_comm]
  exact initialBound

theorem no_kill {a s S x} {side : Bool} (st : Realizes side a s S) (ha : 262≤a)
    (empty : s.parts=[]) (least : ∀p∈S,x≤p) : kills side s x=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  let v:=upper side s x
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=upper_sound st empty least
  change W    ≤    (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W    ≤    v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds st ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold    ≤    N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)    ≤    N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _    ≤    (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _    ≤    (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  have natural : s.denominator*v.denominator*(2*threshold)   ≤   2^s.twos*v.numerator*(threshold+1) := by
    dsimp only [N] at rat
    exact_mod_cast rat
  exact (not_lt_of_ge natural) (of_decide_eq_true yes)
end PP77ZeroBudget

namespace OMA.ElevenParentRapid.GuidedFull
open Finset ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo ≤ p ∧ p ≤ hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

/-- Zero requests the reference test, one keeps the candidate, and a larger
value proposes a proper divisor. Keeping an extra number merely adds a case. -/
def hintedReject (hint : Nat → Nat) (p : Nat) : Bool :=
  match hint p with
  | 0 => excludesComposite p
  | 1 => false
  | d+2 => Core243Event.divisorReject p (d+2)

theorem hintedReject_sound (hint : Nat → Nat) {p : Nat} (hp : p.Prime) :
    hintedReject hint p = false := by
  unfold hintedReject
  split
  · exact Bool.eq_false_iff.mpr (fun h => excludesComposite_sound h hp)
  · rfl
  · exact Bool.eq_false_iff.mpr (fun h => Core243Event.divisorReject_sound h hp)

/-- A certificate can replace this lookup with numeric hints. The proof of
catalogue completeness holds for every possible lookup function. -/
def hints (_p : Nat) : Nat := 0

def choicesWith (hint : Nat → Nat) (side : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded side).contains p && validShape s.parts p &&
    !hintedReject hint p)).insertionSort (· ≤ ·)

private theorem transfer_mem (hint : Nat → Nat) {side a s S p lo hi}
    (r : Realizes side a s S) (hp : p ∈ S) (old : p ∈ choices side s lo hi) :
    p ∈ choicesWith hint side s lo hi := by
  simp only [choices, List.mem_insertionSort, List.mem_filter, Bool.and_eq_true] at old
  simp only [choicesWith, List.mem_insertionSort, List.mem_filter, Bool.and_eq_true]
  exact ⟨old.1, old.2.1, by simp [hintedReject_sound hint (r.state.future _ hp).1]⟩

private theorem transfer_catalog (hint : Nat → Nat) {side a s S lo hi}
    (r : Realizes side a s S) (lo2 : 2 ≤ lo)
    (old : Cata s.openPrimes.toFinset S ((choices side s lo hi).map (tag s)) hi) :
    Cata s.openPrimes.toFinset S ((choicesWith hint side s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choicesWith,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2 ≤ p ∧ p ≤ hi
    omega
  · intro p hp small used
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (old.cover p hp small used)
    have same : q=p := congrArg ElevenRemainingWeight.Entry.p eq
    subst q
    exact List.mem_map.mpr ⟨p,transfer_mem hint r hp hq,eq⟩

inductive Plan where
  | node (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Plan)

def decode (C : Nat) (suff : List Nat) (x : Nat) : Nat :=
  if x==0 then C+1 else
  let v:=x-1
  let p:=suff[v/6]?.getD 0
  let t:=[1,2,4,8,16,23][v%6]?.getD 1
  shifted p t
def getPrices (s : Node) (xs : List Nat) (C : Nat) (codes : List Nat) : Prices :=
  if codes.isEmpty then prices s xs C else s.openPrimes.zip (codes.map (decode C xs))

def valid (s : Node) (xs : List Nat) (C : Nat) (P : Prices) (rich : Bool) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  xs.all (fun p=>(spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && (L ≤ p || (rich && L ≤ PP77DeepHeight.fast s p))))

def failure (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) : Bool :=
  if s.parts=[] then PP77ZeroBudget.kills true s x else
  let ps:=x::xs
  let P:=getPrices s ps scan codes
  let v:=upper s ps x scan P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    valid s ps scan P rich

def leafCut (side : Bool) (s : Node) (count : Nat) : Bool :=
  if count=0 ∧ s.parts=[] then PP77ZeroBudget.kills side s (floor s) else false

def run (side : Bool) : Nat→Node→Plan→Bool
  | 0,_,_=>false
  | k+1,s,.node scale rich codes kids=>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    if leafCut side s kids.length then true else
    let ps:=choicesWith hints side s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>run side k (after s p) t)
end OMA.ElevenParentRapid.GuidedFull
namespace OMA.ElevenParentRapid.GuidedFull
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenReplayCap

private theorem checked {s ps C P rich} (pos : ∀p∈ps,2  ≤  p) (h : valid s ps C P rich=true) :
    coverage s ps C P=true := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h
  simp only [coverage,Bool.and_eq_true,List.all_eq_true]
  refine ⟨h.1,?_⟩
  intro p hp
  rcases Bool.or_eq_true_iff.mp (h.2 _ hp) with e|a
  · exact Bool.or_eq_true_iff.mpr (.inl e)
  · apply Bool.or_eq_true_iff.mpr ∘ Or.inr
    obtain ⟨x,hx,hc⟩:=List.any_eq_true.mp a
    obtain ⟨d,room⟩:=Bool.and_eq_true_iff.mp hc
    apply List.any_eq_true.mpr
    refine ⟨x,hx,Bool.and_eq_true_iff.mpr ⟨d,?_⟩⟩
    rcases Bool.or_eq_true_iff.mp room with small|eff
    · exact decide_eq_true ((of_decide_eq_true small).trans (PP77DeepHeight.fast_ge s (pos _ hp)))
    · exact (Bool.and_eq_true_iff.mp eff).2

private theorem no_failure {side : Bool} {a s S x xs scan rich codes} (r : Realizes side a s S)
    (ha : 262   ≤   a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p   ≤   scan) : failure s scan rich codes x xs=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  unfold failure at yes
  split at yes
  · rename_i empty
    have inc : (excluded true).toFinset⊆(excluded side).toFinset := by
      cases side <;> decide
    have rt : Realizes true a s S := {r with fixed:=r.fixed.mono_left inc}
    have lo := ElevenRemainingWeight.first_lower r.state cat within
    exact Bool.false_ne_true ((PP77ZeroBudget.no_kill rt ha empty lo).symm.trans yes)
  have yesParts:=Bool.and_eq_true_iff.mp yes
  let P:=getPrices s (x::xs) scan codes
  let v:=upper s (x::xs) x scan P
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=coverage_bound r cat within P (checked (fun p hp=>(cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)).1) yesParts.2)
  change W    ≤    (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W    ≤    v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold    ≤    N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)    ≤    N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _    ≤    (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _    ≤    (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  have natural : s.denominator*v.denominator*(2*threshold)   ≤   2^s.twos*v.numerator*(threshold+1) := by
    dsimp only [N] at rat
    exact_mod_cast rat
  exact (not_lt_of_ge natural) (of_decide_eq_true yesParts.1)

private theorem take_covers {side : Bool} {a s S hi C p rich codes} (r : Realizes side a s S)
    (ha : 262  ≤  a) (hp : p∈S) (least : ∀q∈S,p ≤ q) (hhi : p ≤ hi) (wide : hi ≤ C)
    (n : Nat) (xs : List Nat) (mem : p∈xs)
    (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C)
    (ok : (match xs.drop n with | []=>true | x::rest=>hi < x || failure s C rich codes x rest)=true) :
    p∈xs.take n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      have ord := (List.pairwise_cons.mp cat.order).1
      have xp : x ≤ p := by
        rcases List.mem_cons.mp mem with eq|tl
        · exact eq.ge
        · exact ord _ (List.mem_map_of_mem tl)
      have no := no_failure (rich:=rich) (codes:=codes) r ha cat ⟨p,hp,hhi.trans wide⟩
      simp only [List.drop_zero,no,Bool.or_false,decide_eq_true_eq] at ok
      omega
  | succ n ih =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      by_cases eq : p=x
      · exact List.mem_cons.mpr (.inl eq)
      have tail := (List.mem_cons.mp mem).resolve_left eq
      have ord:=List.pairwise_cons.mp cat.order
      have subcat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C := by
        refine ⟨ord.2,fun e he=>cat.bounds e (List.mem_cons_of_mem _ he),?_⟩
        intro q hq upper old
        apply (List.mem_cons.mp (cat.cover q hq upper old)).resolve_left
        intro eqtag
        have qx : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
        have xp : x ≤ p := ord.1 _ (List.mem_map_of_mem tail)
        have := least q hq
        omega
      exact List.mem_cons_of_mem _ (ih xs tail subcat ok)

private theorem zip_cover {α : Type} (xs : List α) (ps : List Nat) {p} (h : p∈ps.take xs.length) :
    ∃x∈xs.zip ps,x.2=p := by
  induction xs generalizing ps with
  | nil => simp at h
  | cons x xs ih =>
    cases ps with
    | nil => simp at h
    | cons q qs =>
      rcases List.mem_cons.mp h with eq|h
      · exact ⟨(x,q),List.mem_cons_self,eq.symm⟩
      · obtain ⟨z,hz,e⟩:=ih qs h
        exact ⟨z,List.mem_cons_of_mem _ hz,e⟩

theorem run_sound {side : Bool} {a} (ha : 262 ≤ a) (fuel : Nat) (s : Node) (t : Plan) (S : Finset Nat)
    (real : Realizes side a s S) : run side fuel s t≠true := by
  induction fuel generalizing s S t with
  | zero => rintro e; cases e
  | succ k ih =>
    obtain ⟨scale,rich,codes,kids⟩:=t
    intro h
    have below:=below_two real ha
    simp only [run,not_le_of_gt below,if_false] at h
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    have wide : hi ≤ C := le_max_left _ _
    let ps:=choicesWith hints side s (floor s) C
    change (if decide (threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos) || decide (2^128  ≤  C+1)
      then false else if leafCut side s kids.length then true else
        (((match ps.drop kids.length with | []=>true | q::qs=>hi < q || failure s C rich codes q qs) &&
        kids.length ≤ ps.length) && (kids.zip ps).all (fun (t,p)=>run side k (after s p) t)))=true at h
    split at h
    · cases h
    rename_i good
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at good
    have gap:=Nat.lt_of_not_ge good.1
    have limit:=Nat.lt_of_not_ge good.2
    obtain ⟨p,hchoice,hp,least,short⟩:=next_live real ha below gap (show hi+1 < 2^128 by omega)
    obtain ⟨low,top⟩:=choice_bounds hchoice
    have noLeaf : leafCut side s kids.length=false := by
      unfold leafCut
      split
      · rename_i test
        exact PP77ZeroBudget.no_kill real ha test.2 (fun q mem=>low.trans (least q mem))
      · rfl
    simp only [noLeaf,Bool.false_eq_true,if_false] at h
    have raw:=mem_candidates real.state hp least s.openPrimes real.nodup rfl low (top.trans wide) limit.le
    have mem:=choice_mem real hp raw short
    have cat:=choices_catalog (present:=side) real.state real.nodup (real.first_two.trans (le_max_left _ _))
      (fun q hq=>low.trans (least q hq)) limit (fun q hq rw lim=>choice_mem real hq rw lim)
    obtain ⟨pair,next⟩:=Bool.and_eq_true_iff.mp h
    have cover:=(Bool.and_eq_true_iff.mp pair).1
    have member := take_covers real ha hp least top wide kids.length ps (transfer_mem hints real hp mem)
      (transfer_catalog hints real (real.first_two.trans (le_max_left _ _)) cat) cover
    obtain ⟨⟨t,q⟩,mq,e⟩:=zip_cover kids ps member
    change q=p at e
    subst q
    exact ih _ t (S.erase p) (after_realizes real hp least short) (List.all_eq_true.mp next _ mq)

end OMA.ElevenParentRapid.GuidedFull

namespace OMA.ElevenGuidedFullChunks
open ElevenCensusReplay ElevenParentRapid ElevenParentRapid.GuidedFull

abbrev Point := Nat × Node

inductive Tree where
  | ref (index : Nat)
  | step (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Tree)

def decodeCodes : Nat → Nat → List Nat × Nat
  | 0,b => ([],b)
  | k+1,b =>
    let digit := b%16
    let (x,t) := if b%2==0 then (0,b/2) else if digit==15 then ((b/16)%256,b/4096)
      else (([1,7,6,13,12,18,19][digit/2]?).getD 0,b/16)
    let (xs,tail) := decodeCodes k t
    (x::xs,tail)

def decodeNodes : Nat → Nat → List Tree → List Tree
  | 0,_,stack => stack
  | k+1,b,stack =>
    let n:=b%32
    if n==31 then decodeNodes k (b/8192) (.ref ((b/32)%256)::stack) else
    let mode:=(b/32)%16
    let scale:=([0,1,2,4,8,16,32,64][mode%8]?).getD 0
    let (codes,t):=decodeCodes ((b/512)%16) (b/8192)
    decodeNodes k t (.step scale (8 ≤ mode) codes (stack.take n)::stack.drop n)

def unpack (n b : Nat) : Tree := (decodeNodes n b []).headD (.ref 0)

def same (p q : Point) : Bool :=
  p.1==q.1 && p.2.first==q.2.first && p.2.twos==q.2.twos &&
  p.2.denominator==q.2.denominator && p.2.parts==q.2.parts && p.2.openPrimes==q.2.openPrimes

private theorem same_sound {p q : Point} (eq : same p q=true) : p=q := by
  rcases p with ⟨k,⟨O,ps,D,z,f⟩⟩
  rcases q with ⟨k',⟨O',ps',D',z',f'⟩⟩
  simp only [same,Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := eq
  rfl

def refMatch (refs : List Point) (i : Nat) (p : Point) : Bool :=
  match refs[i]? with | some q=>same p q | none=>false

def fill (witness : Nat → Plan) : Nat → Tree → Plan
  | 0,.ref i => witness i
  | 0,.step _ _ _ _ => .node 0 false [] []
  | _+1,.ref i => witness i
  | k+1,.step scale rich codes kids => .node scale rich codes (kids.map (fill witness k))

abbrev Pool := Bool → Node → Nat → Nat → List Nat

def checkWith (pool : Pool) (side : Bool) (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i => refMatch refs i (0,s)
  | 0,_,.step _ _ _ _ => false
  | k+1,s,.ref i => refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids =>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    if leafCut side s kids.length then true else
    let ps:=pool side s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>checkWith pool side refs k (after s p) t)

abbrev check := checkWith (choicesWith hints)

/-- A table or specialized enumerator can prove the same subtree claim by
agreeing with the reference catalogue on every input. -/
theorem useExact {pool : Pool}
    (same : ∀ side s lo hi, pool side s lo hi = choicesWith hints side s lo hi)
    {side refs k s t} (ok : checkWith pool side refs k s t = true) :
    check side refs k s t = true := by
  have eq : pool = choicesWith hints := funext fun side => funext fun s =>
    funext fun lo => funext fun hi => same side s lo hi
  subst pool
  exact ok

private theorem all_zip {α β γ : Type} (f : α→β) (a : α→γ→Bool) (b : β→γ→Bool)
    (step : ∀x y,a x y=true → b (f x) y=true) (xs : List α) (ys : List γ)
    (yes : (xs.zip ys).all (fun (x,y)=>a x y)=true) :
    ((xs.map f).zip ys).all (fun (x,y)=>b x y)=true := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at yes
      simpa only [List.map_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true]
        using And.intro (step x y yes.1) (ih ys yes.2)

theorem sound {side : Bool} (refs : List Point) (witness : Nat→Plan)
    (known : ∀i q,refs[i]?=some q → ElevenParentRapid.GuidedFull.run side q.1 q.2 (witness i)=true) :
    ∀k s t,check side refs k s t=true → ElevenParentRapid.GuidedFull.run side k s (fill witness k t)=true := by
  have hit (i k s) (h : refMatch refs i (k,s)=true) :
      ElevenParentRapid.GuidedFull.run side k s (witness i)=true := by
    unfold refMatch at h
    cases e : refs[i]? with
    | none => simp [e] at h
    | some q =>
      rw [e] at h
      have eq := same_sound h
      subst q
      exact known i (k,s) e
  intro k
  induction k with
  | zero =>
    intro s t h
    cases t with
    | ref i => exact hit i 0 s h
    | step => simp [check,checkWith] at h
  | succ k ih =>
    intro s t h
    cases t with
    | ref i => exact hit i (k+1) s h
    | step scale rich codes kids =>
      simp only [check,checkWith] at h
      simp only [fill,ElevenParentRapid.GuidedFull.run,List.length_map]
      split
      · rfl
      · rename_i alive
        simp only [alive,if_false] at h
        split
        · rename_i bad
          simp only [bad,if_true,Bool.false_eq_true] at h
        · rename_i good
          simp only [good,Bool.false_eq_true,if_false] at h
          split
          · rfl
          · rename_i later
            simp only [later,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
            apply Bool.and_eq_true_iff.mpr
            refine ⟨Bool.and_eq_true_iff.mpr h.1,?_⟩
            apply all_zip (fill witness k) (fun t p=>check side refs k (after s p) t)
              (fun t p=>ElevenParentRapid.GuidedFull.run side k (after s p) t) (fun t p=>ih (after s p) t)
            exact h.2

abbrev Closed (side : Bool) (p : Point) := ∃t,ElevenParentRapid.GuidedFull.run side p.1 p.2 t=true

theorem join {side : Bool} (p : Point) (refs : List {q : Point // Closed side q}) (tree : Tree)
    (yes : check side (refs.map Subtype.val) p.1 p.2 tree=true) : Closed side p := by
  classical
  let witness : Nat → Plan := fun (i : Nat) => match refs[i]? with
    | some q=>Classical.choose q.property
    | none=>Plan.node 0 false [] []
  refine ⟨fill witness p.1 tree,sound _ witness ?_ p.1 p.2 tree yes⟩
  intro i q h
  cases e : refs[i]? with
  | none => simp [List.getElem?_map,e] at h
  | some r =>
    have eq : r.val=q := by simpa [List.getElem?_map,e] using h
    subst q
    simpa only [witness,e] using Classical.choose_spec r.property

theorem atRoot {side : Bool} {p : Point} {fuel : Nat} {s : Node} (eq : p=(fuel,s)) (done : Closed side p) :
    ∃t,ElevenParentRapid.GuidedFull.run side fuel s t=true := by
  subst p
  exact done

end OMA.ElevenGuidedFullChunks


namespace OMA.ElevenGuidedFullChunks
open Finset ElevenCensusReplay ElevenReplaySound
theorem close {side : Bool} {fuel : Nat} {s : Node} (done : Closed side (fuel,s)) :
    ∀ (a : Nat) (S : Finset Nat), 262 ≤ a → ¬Realizes side a s S := by
  obtain ⟨plan,hplan⟩ := done
  intro a S ha real
  exact ElevenParentRapid.GuidedFull.run_sound ha fuel s plan S real hplan

abbrev Box := Point × Tree
abbrev Ticket (side : Bool) := {x : Box // Closed side x.1}
abbrev good (side : Bool) (x : Box) (rs : List Box) := check side (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
def give {side : Bool} (x : Box) (rs : List (Ticket side)) (ok : good side x (rs.map Subtype.val)) : Ticket side := by
  refine ⟨x,join x.1 (rs.map (fun r=>⟨r.val.1,r.property⟩)) x.2 ?_⟩
  simpa only [good,List.map_map,Function.comp_def] using ok
end OMA.ElevenGuidedFullChunks

/-! Extract a short, exhaustive list of possible minima after a verified tail cut. -/
namespace OMA.ElevenGuidedFullChunks
open ElevenCensusReplay ElevenParentRapid.GuidedFull
theorem samePool (side : Bool) (s : Node) (lo hi : Nat) :
    tableChoices side s lo hi = choicesWith hints side s lo hi := by
  rw [tableChoices_correct]
  rfl

abbrev rowGood (side : Bool) (x : Box) (rs : List Box) :=
  checkWith tableChoices side (rs.map Prod.fst) x.1.1 x.1.2 x.2 = true

def giveRows {side : Bool} (x : Box) (rs : List (Ticket side))
    (ok : rowGood side x (rs.map Subtype.val)) : Ticket side :=
  give x rs (useExact samePool ok)
end OMA.ElevenGuidedFullChunks

namespace PP77ShapeBook
open OMA.ElevenGuidedFullChunks
private def a0 : Tree := (.step 1 true [] [])
private def a2 : Tree := (.step 1 true [] [a0])
private def a1 : Tree := (.step 1 true [] [a2])
private def a14 : Tree := (.step 1 true [] [a2,a1])
private def a4 : Tree := (.step 1 true [] [a0,a0])
private def a9 : Tree := (.step 1 true [] [a2,a2])
private def a16 : Tree := (.step 1 true [] [a0,a1])
private def a3 : Tree := (.step 1 true [] [a1])
private def a43 : Tree := (.step 1 true [] [a2,a3])
private def a60 : Tree := (.step 8 true [] [a0,a0])
private def a30 : Tree := (.step 4 true [] [(.step 2 true [] [a0])])
private def a54 : Tree := (.step 2 true [] [(.step 2 true [] [])])
private def a24 : Tree := (.step 1 true [] [a4])
private def a8 : Tree := (.step 1 true [] [a24])
private def a19 : Tree := (.step 1 true [] [a8])
private def a48 : Tree := (.step 1 true [] [a19])
private def a27 : Tree := (.step 1 true [] [a0,a3])
private def a13 : Tree := (.step 1 true [] [a3])
private def a5 : Tree := (.step 1 true [] [a13])
private def a42 : Tree := (.step 1 true [] [a9])
private def a47 : Tree := (.step 2 true [] [a2])
private def a31 : Tree := (.step 1 true [] [a2,a0])
private def a18 : Tree := (.step 1 true [] [a31])
private def a22 : Tree := (.step 1 true [] [a5])
private def a17 : Tree := (.step 1 true [] [a0,a0,a2])
private def a55 : Tree := (.step 1 true [] [a1,a0])
private def a26 : Tree := (.step 1 true [] [a55])
private def a57 : Tree := (.step 1 true [] [a0,a4])
private def a7 : Tree := (.ref 0)
private def a20 : Tree := (.step 1 true [] [a0,a0,a0])
private def a46 : Tree := (.step 1 true [] [a27])
private def a10 : Tree := (.step 1 true [] [a0,a2])
private def a6 : Tree := (.step 1 true [] [a10])
private def a23 : Tree := (.step 1 true [] [a6])
private def a21 : Tree := (.ref 2)
private def a56 : Tree := (.step 1 true [] [a4,a0])
private def a15 : Tree := (.ref 1)
private def a25 : Tree := (.step 2 true [] [a0,a0])
private def a58 : Tree := (.step 1 true [] [a3,a0])
private def a32 : Tree := (.step 1 true [] [a4,a2])
private def a59 : Tree := (.step 2 true [] [a1])
private def a11 : Tree := (.step 2 true [] [(.step 2 true [] [a0])])
private def a41 : Tree := (.step 2 true [] [a0,(.step 2 true [] [a0])])
private def a12 : Tree := (.step 1 true [] [a22])
private def a35 : Tree := (.step 1 true [] [a0,a0,a1])
private def a53 : Tree := (.step 1 true [] [a4,a1])
private def a40 : Tree := (.step 1 true [] [a12])
private def a52 : Tree := (.step 1 true [] [a18])
private def a39 : Tree := (.step 4 true [] [a0,a0])
private def a38 : Tree := (.ref 3)
private def a37 : Tree := (.step 2 true [] [a11])
private def a51 : Tree := (.step 1 true [] [(.step 2 true [] [a0])])
private def a29 : Tree := (.step 1 true [] [a16])
private def a28 : Tree := (.step 2 true [] [a0,a0,a0])
private def a45 : Tree := (.step 4 true [] [a0,a0,a0])
private def a34 : Tree := (.step 2 true [] [a0,a0,a0,a0])
private def a44 : Tree := (.step 1 true [] [a3,a2])
private def a33 : Tree := (.step 2 true [] [(.step 4 true [] [a0])])
private def a50 : Tree := (.step 1 true [] [a1,a1])
private def a36 : Tree := (.step 1 true [] [a14])
private def a49 : Tree := (.step 4 true [] [(.step 4 true [] [a0])])
private def atom (i : Nat) : Tree := (if i<30 then (if i<15 then (if i<7 then (if i<3 then (if i<1 then a0 else (if i<2 then a1 else a2)) else (if i<5 then (if i<4 then a3 else a4) else (if i<6 then a5 else a6))) else (if i<11 then (if i<9 then (if i<8 then a7 else a8) else (if i<10 then a9 else a10)) else (if i<13 then (if i<12 then a11 else a12) else (if i<14 then a13 else a14)))) else (if i<22 then (if i<18 then (if i<16 then a15 else (if i<17 then a16 else a17)) else (if i<20 then (if i<19 then a18 else a19) else (if i<21 then a20 else a21))) else (if i<26 then (if i<24 then (if i<23 then a22 else a23) else (if i<25 then a24 else a25)) else (if i<28 then (if i<27 then a26 else a27) else (if i<29 then a28 else a29))))) else (if i<45 then (if i<37 then (if i<33 then (if i<31 then a30 else (if i<32 then a31 else a32)) else (if i<35 then (if i<34 then a33 else a34) else (if i<36 then a35 else a36))) else (if i<41 then (if i<39 then (if i<38 then a37 else a38) else (if i<40 then a39 else a40)) else (if i<43 then (if i<42 then a41 else a42) else (if i<44 then a43 else a44)))) else (if i<53 then (if i<49 then (if i<47 then (if i<46 then a45 else a46) else (if i<48 then a47 else a48)) else (if i<51 then (if i<50 then a49 else a50) else (if i<52 then a51 else a52))) else (if i<57 then (if i<55 then (if i<54 then a53 else a54) else (if i<56 then a55 else a56)) else (if i<59 then (if i<58 then a57 else a58) else (if i<60 then a59 else a60))))))
private def readCount (b : Nat) : Nat×Nat :=
  if b%2=0 then (0,b/2) else if b%4=1 then (1,b/4) else if b%8=3 then (2,b/8) else ((b/8)%32,b/256)

private def decode : Nat→Nat→List Tree→List Tree
  | 0,_,stack=>stack
  | k+1,b,stack=>
    if b%2=0 then decode k (b/2) (a0::stack)
    else if b%4=1 then decode k (b/16) (atom (1+(b/4)%4)::stack)
    else if b%8=3 then decode k (b/512) (atom (5+(b/8)%64)::stack)
    else
      let (n,t):=readCount (b/8)
      if n=31 then decode k (t/256) (.ref (t%256)::stack)
      else decode k (t/8) (.step (2^(t%8)) true [] (stack.take n)::stack.drop n)
def unpack (n b : Nat) := (decode n b []).headD (.ref 0)
end PP77ShapeBook

namespace PP77MiddleMinima
open Finset OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound OMA.ElevenGuidedFullChunks
def patterns : List (List Nat) := [[4], [1, 3], [2, 2], [1, 1, 2], [1, 1, 1, 1]]
def minima : Finset Nat := {281,431,563,647,751,761,863,1097,1151,1523,1951,2591}
def root (parts : List Nat) : Node := ⟨[47,61,73,127],parts,553314964869,40,128⟩
def accounts (parts : List Nat) (S : Finset Nat) := ∀ j,0<j → parts.count j = count S j
private theorem split_cost {U : Finset Nat} (total : ∑r∈U,cost r=4) : ∃ ps∈patterns,accounts ps U := by
  have small (r : Nat) (hr : r∈U) : cost r≤4 := by rw [←total]; exact Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) hr
  have high (k : Nat) (hk : 4<k) : count U k=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hit
    obtain ⟨hr,eq⟩:=Finset.mem_filter.mp hit
    have h:=small r hr
    omega
  have sum := (partition_value U (fun p hp=>(small p hp).trans (by decide))).trans total
  change count U 1+2*count U 2+3*count U 3+4*count U 4+5*count U 5=4 at sum
  rw [high 5 (by decide)] at sum
  have choices : (count U 1=0 ∧ count U 2=0 ∧ count U 3=0 ∧ count U 4=1) ∨ (count U 1=1 ∧ count U 2=0 ∧ count U 3=1 ∧ count U 4=0) ∨ (count U 1=0 ∧ count U 2=2 ∧ count U 3=0 ∧ count U 4=0) ∨ (count U 1=2 ∧ count U 2=1 ∧ count U 3=0 ∧ count U 4=0) ∨ (count U 1=4 ∧ count U 2=0 ∧ count U 3=0 ∧ count U 4=0) := by
    by_cases h4 : 0<count U 4
    · left; omega
    by_cases h3 : 0<count U 3
    · right; left; omega
    by_cases h2 : count U 2=2
    · right; right; left; omega
    by_cases h1 : count U 2=1
    · right; right; right; left; omega
    · right; right; right; right; omega
  rcases choices with h|h|h|h|h
  · refine ⟨[4],by decide,?_⟩
    obtain ⟨h1,h2,h3,h4⟩:=h
    intro j pos
    rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ 4<j by omega) with rfl|rfl|rfl|rfl|large
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
    · rw [h4]; decide
    · rw [high _ large]
      simp [show 4≠j by omega]
  · refine ⟨[1,3],by decide,?_⟩
    obtain ⟨h1,h2,h3,h4⟩:=h
    intro j pos
    rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ 4<j by omega) with rfl|rfl|rfl|rfl|large
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
    · rw [h4]; decide
    · rw [high _ large]
      simp [show 1≠j by omega, show 3≠j by omega]
  · refine ⟨[2,2],by decide,?_⟩
    obtain ⟨h1,h2,h3,h4⟩:=h
    intro j pos
    rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ 4<j by omega) with rfl|rfl|rfl|rfl|large
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
    · rw [h4]; decide
    · rw [high _ large]
      simp [show 2≠j by omega]
  · refine ⟨[1,1,2],by decide,?_⟩
    obtain ⟨h1,h2,h3,h4⟩:=h
    intro j pos
    rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ 4<j by omega) with rfl|rfl|rfl|rfl|large
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
    · rw [h4]; decide
    · rw [high _ large]
      simp [show 1≠j by omega, show 2≠j by omega]
  · refine ⟨[1,1,1,1],by decide,?_⟩
    obtain ⟨h1,h2,h3,h4⟩:=h
    intro j pos
    rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ 4<j by omega) with rfl|rfl|rfl|rfl|large
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
    · rw [h4]; decide
    · rw [high _ large]
      simp [show 1≠j by omega]
structure Exclusions : Prop where
  h0 : Closed true (81,(⟨[61, 73, 127, 281],[3],1102705710129,41,282⟩ : Node))
  h1 : Closed true (81,(⟨[61, 73, 127, 281],[1, 2],1102705710129,41,282⟩ : Node))
  h2 : Closed true (81,(⟨[61, 73, 127, 281],[1, 1, 1],1102705710129,41,282⟩ : Node))
  h3 : Closed true (81,(⟨[47, 61, 73, 127, 431],[1],8832546291057,44,432⟩ : Node))
  h4 : Closed true (81,(⟨[61, 73, 127, 563],[3],2209335639867,42,564⟩ : Node))
  h5 : Closed true (81,(⟨[61, 73, 127, 563],[1, 2],2209335639867,42,564⟩ : Node))
  h6 : Closed true (81,(⟨[61, 73, 127, 563],[1, 1, 1],2209335639867,42,564⟩ : Node))
  h7 : Closed true (81,(⟨[47, 61, 73, 127, 647],[],4419688670003,43,648⟩ : Node))
  h8 : Closed true (81,(⟨[61, 73, 127, 751],[4],8841266779077,44,752⟩ : Node))
  h9 : Closed true (81,(⟨[61, 73, 127, 751],[1, 3],8841266779077,44,752⟩ : Node))
  h10 : Closed true (81,(⟨[61, 73, 127, 751],[2, 2],8841266779077,44,752⟩ : Node))
  h11 : Closed true (81,(⟨[61, 73, 127, 751],[1, 1, 2],8841266779077,44,752⟩ : Node))
  h12 : Closed true (81,(⟨[61, 73, 127, 751],[1, 1, 1, 1],8841266779077,44,752⟩ : Node))
  h13 : Closed true (81,(⟨[47, 61, 73, 761],[3],1105177659489,41,762⟩ : Node))
  h14 : Closed true (81,(⟨[47, 61, 73, 761],[1, 2],1105177659489,41,762⟩ : Node))
  h15 : Closed true (81,(⟨[47, 61, 73, 761],[1, 1, 1],1105177659489,41,762⟩ : Node))
  h16 : Closed true (81,(⟨[47, 61, 73, 127, 863],[1],17685585728961,45,864⟩ : Node))
  h17 : Closed true (81,(⟨[47, 73, 127, 1097],[2],1105622070057,41,1098⟩ : Node))
  h18 : Closed true (81,(⟨[47, 73, 127, 1097],[1, 1],1105622070057,41,1098⟩ : Node))
  h19 : Closed true (81,(⟨[47, 61, 73, 127, 1151],[2],70762836062691,47,1152⟩ : Node))
  h20 : Closed true (81,(⟨[47, 61, 73, 127, 1151],[1, 1],70762836062691,47,1152⟩ : Node))
  h21 : Closed true (81,(⟨[47, 61, 73, 1523],[3],2211807589227,42,1524⟩ : Node))
  h22 : Closed true (81,(⟨[47, 61, 73, 1523],[1, 2],2211807589227,42,1524⟩ : Node))
  h23 : Closed true (81,(⟨[47, 61, 73, 1523],[1, 1, 1],2211807589227,42,1524⟩ : Node))
  h24 : Closed true (81,(⟨[47, 73, 127, 1951],[4],17697008138679,45,1952⟩ : Node))
  h25 : Closed true (81,(⟨[47, 73, 127, 1951],[1, 3],17697008138679,45,1952⟩ : Node))
  h26 : Closed true (81,(⟨[47, 73, 127, 1951],[2, 2],17697008138679,45,1952⟩ : Node))
  h27 : Closed true (81,(⟨[47, 73, 127, 1951],[1, 1, 2],17697008138679,45,1952⟩ : Node))
  h28 : Closed true (81,(⟨[47, 73, 127, 1951],[1, 1, 1, 1],17697008138679,45,1952⟩ : Node))
  h29 : Closed true (81,(⟨[47, 61, 73, 127, 2591],[],17699247826859,45,2592⟩ : Node))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 5000000 in
private theorem exclude {a m : Nat} {S : Finset Nat} {ps : List Nat} (ha : 262≤a)
    (exc : Exclusions) (list : ps∈patterns) (val : m∈minima)
    (real : Realizes true a (root ps) S) (mem : m∈S) (least : ∀q∈S,m≤q) : False := by
  have small : m+1<2^128 := (show ∀n∈minima,n+1<2^128 by decide +kernel) m val
  have next:=after_realizes real mem least small
  have paid : cost m=0 ∨ cost m∈ps := by
    by_cases h:cost m=0
    · exact Or.inl h
    · right
      apply List.count_pos_iff.mp
      have counts:=real.counts (cost m) (by omega)
      change ps.count (cost m)=count S (cost m) at counts
      rw [counts]
      exact count_pos mem
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at list
  simp only [minima,Finset.mem_insert,Finset.mem_singleton] at val
  rcases list with rfl|rfl|rfl|rfl|rfl
  · rcases val with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (show ¬(cost 281=0 ∨ cost 281∈([4] : List Nat)) by decide +kernel) paid
    · exact (show ¬(cost 431=0 ∨ cost 431∈([4] : List Nat)) by decide +kernel) paid
    · exact (show ¬(cost 563=0 ∨ cost 563∈([4] : List Nat)) by decide +kernel) paid
    · exact close exc.h7 a _ ha next
    · exact close exc.h8 a _ ha next
    · exact (show ¬(cost 761=0 ∨ cost 761∈([4] : List Nat)) by decide +kernel) paid
    · exact (show ¬(cost 863=0 ∨ cost 863∈([4] : List Nat)) by decide +kernel) paid
    · exact (show ¬(cost 1097=0 ∨ cost 1097∈([4] : List Nat)) by decide +kernel) paid
    · exact (show ¬(cost 1151=0 ∨ cost 1151∈([4] : List Nat)) by decide +kernel) paid
    · exact (show ¬(cost 1523=0 ∨ cost 1523∈([4] : List Nat)) by decide +kernel) paid
    · exact close exc.h24 a _ ha next
    · exact close exc.h29 a _ ha next
  · rcases val with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact close exc.h0 a _ ha next
    · exact close exc.h3 a _ ha next
    · exact close exc.h4 a _ ha next
    · exact (show ¬(cost 647=0 ∨ cost 647∈([1,3] : List Nat)) by decide +kernel) paid
    · exact close exc.h9 a _ ha next
    · exact close exc.h13 a _ ha next
    · exact close exc.h16 a _ ha next
    · exact (show ¬(cost 1097=0 ∨ cost 1097∈([1,3] : List Nat)) by decide +kernel) paid
    · exact (show ¬(cost 1151=0 ∨ cost 1151∈([1,3] : List Nat)) by decide +kernel) paid
    · exact close exc.h21 a _ ha next
    · exact close exc.h25 a _ ha next
    · exact (show ¬(cost 2591=0 ∨ cost 2591∈([1,3] : List Nat)) by decide +kernel) paid
  · rcases val with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (show ¬(cost 281=0 ∨ cost 281∈([2,2] : List Nat)) by decide +kernel) paid
    · exact (show ¬(cost 431=0 ∨ cost 431∈([2,2] : List Nat)) by decide +kernel) paid
    · exact (show ¬(cost 563=0 ∨ cost 563∈([2,2] : List Nat)) by decide +kernel) paid
    · exact (show ¬(cost 647=0 ∨ cost 647∈([2,2] : List Nat)) by decide +kernel) paid
    · exact close exc.h10 a _ ha next
    · exact (show ¬(cost 761=0 ∨ cost 761∈([2,2] : List Nat)) by decide +kernel) paid
    · exact (show ¬(cost 863=0 ∨ cost 863∈([2,2] : List Nat)) by decide +kernel) paid
    · exact close exc.h17 a _ ha next
    · exact close exc.h19 a _ ha next
    · exact (show ¬(cost 1523=0 ∨ cost 1523∈([2,2] : List Nat)) by decide +kernel) paid
    · exact close exc.h26 a _ ha next
    · exact (show ¬(cost 2591=0 ∨ cost 2591∈([2,2] : List Nat)) by decide +kernel) paid
  · rcases val with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact close exc.h1 a _ ha next
    · exact (show ¬(cost 431=0 ∨ cost 431∈([1,1,2] : List Nat)) by decide +kernel) paid
    · exact close exc.h5 a _ ha next
    · exact (show ¬(cost 647=0 ∨ cost 647∈([1,1,2] : List Nat)) by decide +kernel) paid
    · exact close exc.h11 a _ ha next
    · exact close exc.h14 a _ ha next
    · exact (show ¬(cost 863=0 ∨ cost 863∈([1,1,2] : List Nat)) by decide +kernel) paid
    · exact close exc.h18 a _ ha next
    · exact close exc.h20 a _ ha next
    · exact close exc.h22 a _ ha next
    · exact close exc.h27 a _ ha next
    · exact (show ¬(cost 2591=0 ∨ cost 2591∈([1,1,2] : List Nat)) by decide +kernel) paid
  · rcases val with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact close exc.h2 a _ ha next
    · exact (show ¬(cost 431=0 ∨ cost 431∈([1,1,1,1] : List Nat)) by decide +kernel) paid
    · exact close exc.h6 a _ ha next
    · exact (show ¬(cost 647=0 ∨ cost 647∈([1,1,1,1] : List Nat)) by decide +kernel) paid
    · exact close exc.h12 a _ ha next
    · exact close exc.h15 a _ ha next
    · exact (show ¬(cost 863=0 ∨ cost 863∈([1,1,1,1] : List Nat)) by decide +kernel) paid
    · exact (show ¬(cost 1097=0 ∨ cost 1097∈([1,1,1,1] : List Nat)) by decide +kernel) paid
    · exact (show ¬(cost 1151=0 ∨ cost 1151∈([1,1,1,1] : List Nat)) by decide +kernel) paid
    · exact close exc.h23 a _ ha next
    · exact close exc.h28 a _ ha next
    · exact (show ¬(cost 2591=0 ∨ cost 2591∈([1,1,1,1] : List Nat)) by decide +kernel) paid
set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
theorem uniform (exc : Exclusions) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
  refine ⟨0,?_⟩
  intro p U prime large pr bal no total witness
  have hp : Odd p := prime.odd_of_ne_two (by omega)
  have dvd : 257 ∣ (2:Nat)^(8*p)+1 := by
    have h := hp.nat_add_dvd_pow_add_pow (256:Nat) 1
    rw [one_pow] at h
    rw [pow_mul,show (2:Nat)^8=256 by decide]
    exact h
  have restored : (2^(8*p)+1)*2^40*(∏ r∈U,(r+1)) =
      2^(8*p+1)*553314964869*(∏r∈U,r) := by
    calc
      _ = ((2^(8*p)+1)/257*257)*2^40*(∏r∈U,(r+1)) := by rw [Nat.div_mul_cancel dvd]
      _ = 257*(((2^(8*p)+1)/257)*2^40*(∏r∈U,(r+1))) := by ring
      _ = _ := by rw [bal];ring
  let O := ([47,61,73,127] : List Nat).toFinset
  have disj : Disjoint O U := by
    apply Finset.disjoint_left.mpr
    intro r slot mem
    have h : ∀q∈O,q≤127 := by decide
    exact (h r slot).not_gt (pr r mem).1
  have den : denominator 4 O=553314964869 := by decide
  have state : State (8*p) 40 4 O U :=
    ⟨by decide,fun r h=>⟨(pr r h).2.1,by have := (pr r h).1;omega⟩,
     disj,no,total,by simpa only [den] using restored⟩
  have fixed : Disjoint (excluded true).toFinset U := by
    apply Finset.disjoint_left.mpr
    intro r old mem
    have h : ∀q∈(excluded true).toFinset,q≤127 ∨ q∈({257,331,661}:Finset Nat) := by decide
    rcases h r old with low | bad
    · exact low.not_gt (pr r mem).1
    · exact (pr r mem).2.2 bad


  obtain ⟨m,mem,val,least⟩:=witness
  obtain ⟨ps,list,counts⟩:=split_cost total
  have sum : ps.sum=4 := (show ∀xs∈patterns,xs.sum=4 by decide) ps list
  have nz : 0∉ps := (show ∀xs∈patterns,0∉xs by decide) ps list
  have st : Realizes true (8*p) (root ps) U := by
    refine ⟨?_,?_,(by decide : ([47,61,73,127] : List Nat).Nodup),nz,counts,?_,fun r hr=>(pr r hr).1,fixed,?_⟩
    · change State (8*p) 40 ps.sum O U
      rwa [sum]
    · change 553314964869=denominator ps.sum O
      rw [sum,den]
    · change ps.sum≤5
      omega
    · exact (by decide : 2≤128)
  exact (exclude (by omega) exc list val st mem least).elim
end PP77MiddleMinima

namespace PP77MiddleMinima
open OMA.ElevenGuidedFullChunks OMA.ElevenCensusReplay
private def box0 : Box := ((81,⟨[61, 73, 127, 281],[3],1102705710129,41,282⟩),PP77ShapeBook.unpack 39 0x11fe1f05fc99940ff04fc5b119a5c3c3c3c3fa1e1f0fa87c3c3c3c3c3c13f12594)
private def box1 : Box := ((74,⟨[127, 281, 383, 9343, 16381, 1048573, 7995391],[2],40564822923038846104737260812137,106,7995392⟩),PP77ShapeBook.unpack 55 0x8dfa27f530b81fe1e1f4acb60303fc3c3e21b59d6c93f2fea47e11fede5ec5aec7e5bd54cbef2f4f8faa7f4bc3f76a9e5c46)
private def box2 : Box := ((76,⟨[61, 127, 281, 383, 9343, 16381, 524287],[2],154742686013450573468102313,88,524288⟩),PP77ShapeBook.unpack 68 0x28fd2bf03fd59304cb61e09f8e8d562c9f881fe63681fe636a7cba78791fe372fa2c3eb64da6c032f890d93f03fc0ff21a4441f0f9ad443c3e1f559c8)
private def box3 : Box := ((77,⟨[61, 281, 383, 8191, 9343, 18287],[],2361205531133432540101,72,18288⟩),PP77ShapeBook.unpack 41 0x1f0f03fc43e1fc9a8781fe02c0ff04fd76643eb3150f87c1e1f4b0f0f0f887c3e07f9ec649b)
private def box4 : Box := ((78,⟨[61, 73, 127, 281, 383, 16381],[2],2306096905669888689,62,16382⟩),PP77ShapeBook.unpack 70 0x24fc3c3e1f0787ce6aa47f93e1f0781fe1f0f86cb61e1f10f498787cc61e1f0f0f83e1590c3c3c3e1f50f0f558c791fe2430183c3ed30f83c3c13f598827e14)
private def box5 : Box := ((79,⟨[61, 73, 127, 281, 383, 8191],[2],1153118842216107579,61,8192⟩),PP77ShapeBook.unpack 75 0x4ff878781fe07f83e232e4d6689f91fe5e5f904c8ff27d2981fe07f82b03fca030f81fe07c3c3e0f0f8781fe0f8a8a8065f0f87c230197a7a7a97e3c3c3c3f36418bc06)
private def box6 : Box := ((77,⟨[73, 281, 487, 1523, 16381],[2],576466517665648089,60,16382⟩),PP77ShapeBook.unpack 58 0x11ff04fc3fa9b2fa37fa1f04fc13f03187d4f621f6d88c3c3fb287f87c561e1e1f50f87ead29e9e20b813f0bd4624bdd8)
private def box7 : Box := ((77,⟨[73, 761, 1123, 1951, 8191],[2],2305988309483568027,62,8192⟩),PP77ShapeBook.unpack 90 0x93f4fd57f4dfac4ff53afac8c04fe3e70861794f75ea1f19d70f87c3e07f855443ed31237ea5f6e5e03fc2f2f97512e4c8ffd98df5050f81feb2b0f8787cac361f0f83e2b10f890c)
private def box8 : Box := ((79,⟨[61, 73, 281, 761, 1151],[],281677474851211,49,1152⟩),PP77ShapeBook.unpack 67 0xf0f0f81fe07fa81fe07f977461e7b0f0f0f0f98d43e07f827e01f0f87e5362b0fbcd43c3c0ff07cad43c3c3c3c3e7b018ec3e1e1e1f0f8787c86a1e1f07a4c575b)
private def box9 : Box := ((73,⟨[73, 127, 1123, 4603, 8191, 15607, 24571],[],38686516326405339938276261,86,24572⟩),PP77ShapeBook.unpack 30 0xff03fd4c61f15887c0ff2d81fe7b5a580c3e07f87d4969b11d878787c3eba9b)
private def box10 : Box := ((74,⟨[73, 127, 1123, 4603, 6143, 8191, 15607],[],9672022701278254985178913,84,15608⟩),PP77ShapeBook.unpack 45 0xff0f8781fe09f87d566d0ac1e1f50f827e0f8ae43e9b340ff03fe4861fd0fc181feba0b0f87c648613)
private def box11 : Box := ((76,⟨[73, 127, 1123, 1951, 4603, 6143],[],147610829334825782599,68,6144⟩),PP77ShapeBook.unpack 62 0x3c0ff0f87c0ff0f8787c07f8a83e1f0f8781feaa2287c0ff240ff2561e1e1e1f0f0fa87c46a0fbdc6c261f0fcc87c961e1e1f0787c03)
private def box12 : Box := ((80,⟨[73, 127, 281, 487],[1, 2],8803568538243,44,488⟩),PP77ShapeBook.unpack 67 0x8ff24fc0ff03fd40ff684bd3e5f62c9ecb24fc9ff23fcf69543fd4b97b27e4327d369b0787c3e9b0f87da6149cd46130f81fe2a9b907c3e29e178b97)
private def box13 : Box := ((80,⟨[61, 73, 127, 1123],[1, 2],4406898620907,43,1124⟩),PP77ShapeBook.unpack 49 0xbe47f87c3e49ca7c0ff098781fe0f81fea1f0f05ff544d9361e1e1f7987878787c6d4be5f2fc4c5e2f6f4e17)
private def box14 : Box := ((81,⟨[61, 73, 127, 281],[1, 2],1102705710129,41,282⟩),PP77ShapeBook.unpack 48 0x4df927e1e1f07e43c3e1f50fa87c6c061317cb8a647f9bc8ff4191fea49fa4be5b0f1997c561f032165e7304ffe5e)
private def box15 : Box := ((74,⟨[61, 127, 8191, 131071, 1568767, 21005311, 25161727],[1],5316912092480886632406305646730969143,123,25161728⟩),PP77ShapeBook.unpack 39 0xc9f9ed1ff12f978ba746fc58993883fd54be4f137ede5c87fa6dbe2226)
private def box16 : Box := ((75,⟨[61, 127, 6143, 8191, 131071, 1568767, 21005311],[1],1298074292917576229281556690757687,111,21005312⟩),PP77ShapeBook.unpack 73 0x24fe1e49fa1fe2f0f51886a364c0ff50f80ffd50fc887d861e1f15878787c0309927e5e28d3c97f563fd48ff523fd730518bcbd3e4e5e5ec7f8be9f114629e33)
private def box17 : Box := ((75,⟨[61, 73, 127, 281, 8191, 131071, 1568767, 25161727],[1],5192297212503086837921635520244969,113,25161728⟩),PP77ShapeBook.unpack 66 0x197fd06fd45a6a22cbf972f02cbe9bfa93f127e24fc93f11a02f681fe158a64db2f88c66125e9d13f2db1fe4f37d4627)
private def box18 : Box := ((75,⟨[73, 127, 281, 8191, 131071, 1568767, 23982271],[1],81129643786787256773977932417117,107,23982272⟩),PP77ShapeBook.unpack 41 0x197f03fd43c3c3eba8b04fc430f0fd58a8c93f4f8d1fe49fa814beafaec8fa97c9e)
private def box19 : Box := ((75,⟨[61, 73, 127, 6143, 131071, 1568767, 27620051],[],5070602764521383374337799288767,103,27620052⟩),PP77ShapeBook.unpack 29 0x17f05fc46bab0f8ad6640ff1181ff21f0f93645883c3c3c3c3ea0b)
private def box20 : Box := ((75,⟨[73, 127, 6143, 8191, 131071, 1568767, 17552383],[1],1298074280760704222232439562066523,111,17552384⟩),PP77ShapeBook.unpack 30 0xa3f2b2cbd13f2c893f51a869ec580cbcbdbe49faa1fe28)
private def box21 : Box := ((75,⟨[61, 73, 281, 6143, 131071, 1568767, 24966167],[],10141205490013071889095428551717,104,24966168⟩),PP77ShapeBook.unpack 17 0x7f81febdc6c3f5b118787c3c3c3c3eba)
private def box22 : Box := ((74,⟨[61, 127, 8191, 131071, 1572607, 21005311, 25100287],[1],5316912100239481454146757066333804343,123,25100288⟩),PP77ShapeBook.unpack 84 0x127e1e07fa84653f927f4f9745fc09783e2f227e49fb3671a97f0276d552f87a8c1f569e87c96aa5faf2fa8bd9f3a1fea25e46fd97f759465963fc8f09e)
private def box23 : Box := ((74,⟨[73, 127, 281, 8191, 131071, 1572607, 25100287, 31981567],[1],2722259039801592571239571716148550051043,132,31981568⟩),PP77ShapeBook.unpack 71 0x137e5e5f63fca1788647f8aff4f0b7f550fa6d496a07f944bf88d13f0be4bf817855a9c8c9fbac2e9e002f0865e)
private def box24 : Box := ((75,⟨[61, 73, 127, 281, 8191, 131071, 1572607, 25100287],[1],5192297220079839954234070978606569,113,25100288⟩),PP77ShapeBook.unpack 52 0x4ffe837e00ff03fd83503e1f21a43c3ea4309a79744fd50ffd2f47c97f47fcbaa32c2264f29f27)
private def box25 : Box := ((75,⟨[61, 127, 383, 8191, 131071, 1572607, 21005311],[1],81129643433627726923529119663287,107,21005312⟩),PP77ShapeBook.unpack 27 0x8ffa8787d43e1f105878787d364309b1fe87fa7e862554)
private def box26 : Box := ((75,⟨[61, 73, 281, 383, 8191, 3120643, 4194271],[1],39614088644788115243269075227,96,4194272⟩),PP77ShapeBook.unpack 101 0xaff524fc1725fc0707f83e25e5f43fcbe4bfa8ac46066f9b93dbc2f29fc4615a2fe31fe17c8c1911fea30bc2fa27e9f44fc007f948dfaaa37e11fe0b0bc0f4e27a72d75d4ba3e45e43)
private def box27 : Box := ((76,⟨[61, 73, 127, 281, 383, 8191, 131071, 1572607],[1],79228171187468043790561007721,97,1572608⟩),PP77ShapeBook.unpack 90 0x29fe29f6f8b162f897b49bf0197e265e2e21f565817f043f36a49fa4c3c93f58980261f03fca1f0f827e69aa8a07f81fe207fc87c1f57d8787c461e1e1f158e94a6a987c466f9754e)
private def box28 : Box := ((76,⟨[61, 73, 127, 281, 6143, 8191, 131071, 1568767],[1],1267650737026375909942612722921,101,1568768⟩),PP77ShapeBook.unpack 93 0xa3f83fe2b1ed5e627d0ff68b882fe2e4d4268bf88792fe6f84178bc3d0ff27ca129e6d0609f81fe0781fed51187f743c3d870b04fff20bffd8ff2f9781fea32f08bfae2c369f17ebebb0ee9e)
private def box29 : Box := ((76,⟨[73, 127, 281, 6143, 8191, 131071, 1495231],[1],19807042145092867788079226973,95,1495232⟩),PP77ShapeBook.unpack 42 0x247e23fd462f92feaa9f2fa927e5c53a94628c2fe2de3e4409feaaa97a744fc5c)
private def box30 : Box := ((76,⟨[61, 73, 383, 6143, 8191, 131071, 3425951],[],9903524805214394425554183739,94,3425952⟩),PP77ShapeBook.unpack 29 0x1fe0bf813f6ea827ec3503fca2a07f87b6c3e1fc9a8a83f5643)
private def box31 : Box := ((76,⟨[61, 127, 281, 383, 6143, 149503, 1048447],[1],618970472842559504911140513,90,1048448⟩),PP77ShapeBook.unpack 125 0x327f2faec8bf91fedc47f91fe5f282e47f91fe63fc2f05e24fc49fa262a7c9c49f8b8bcdf6f127e24fcdf61837c5c9bf25fc49f848ff52f0b85e493f07c472c7f93fe89897f24fc178087f85e51fe15e9f6ec505e9)
private def box32 : Box := ((76,⟨[61, 73, 127, 281, 383, 6143, 196583, 524287],[],9903533986439577349317359723,94,524288⟩),PP77ShapeBook.unpack 73 0x27e09f827eaaa211fca87c3e1f4d8ec503fc07fb6c13f68ac40f03fc0ff68aa81ff3b03fc3ed619d8e62581fe0bfe81fe0f8781fe2b0203c13fd100b)
private def box33 : Box := ((75,⟨[73, 127, 281, 383, 6143, 262111, 499711, 524287],[1],324518764954488429837842782441923,109,524288⟩),PP77ShapeBook.unpack 79 0x91fa27e99f92ffa0137e2b28bea5f4f1babbaaa05fc07fa87c6f604e4bf80ff0f81fe5503fc3e4d87d43e0f318655b81f19478e61f15)
private def box34 : Box := ((72,⟨[61, 127, 281, 6143, 524221, 1568767, 16777183, 38273023],[1],5444517987760641491085241638308577768573,133,38273024⟩),PP77ShapeBook.unpack 68 0x14ffa1feaa1e8bf8a9e07f9469e24fd4be5f3ac47fadcc92afd492f937e2eb50c027e534e3c5f0f83fc2f27abc783343fc464e)
private def box35 : Box := ((73,⟨[61, 73, 127, 281, 6143, 524221, 1568767, 16777183],[1],10384594211607659756827221084588123,114,16777184⟩),PP77ShapeBook.unpack 83 0x5bfa47e9f2724fcbe22fa786822f947a343fd4642fecdf82376047fa1fea334131c5aa27e0f927e51fa9a5f4dc7dbc52f91845b87c3e2314617)
private def box36 : Box := ((73,⟨[61, 73, 127, 281, 383, 524221, 1572607, 16777183],[1],649037139235712422733916232610523,110,16777184⟩),PP77ShapeBook.unpack 84 0xb3f11b37e51f893f65fc2803728bf1f12fe017dbcbe6f27866cbfab27e5f14f55197f5545fc0ff69544b176691fed089f85c17)
private def box37 : Box := ((74,⟨[61, 73, 127, 281, 383, 524221, 524287, 1572607],[1],20282411810044270183969307591547,105,1572608⟩),PP77ShapeBook.unpack 83 0x22bf05fc0ff6c87c437d85c1e9c2647fa7d7c297847f91ffa97f8143fc523fc2f2f2fa19ed13f31a1fe28df3da2623fc5f52f1bd487faa1fe5e178bf29f47)
private def box38 : Box := ((74,⟨[61, 73, 127, 281, 6143, 524221, 524287, 1568767],[1],324518588455591448870032189597947,109,1568768⟩),PP77ShapeBook.unpack 78 0x1b3f11a7a2fe55a78bd6310992fe8e47fa7947f84e1baf32fe2f43fc9f52f08ff8e6f170be47fa785e9191fea47fa7a8bc5f4da7c9e9f4e37927e4ea9e)
private def box39 : Box := ((75,⟨[61, 73, 127, 281, 383, 6143, 524221, 524287],[1],79228221513131985130502062203,97,524288⟩),PP77ShapeBook.unpack 61 0x117f92fe87fd7945f4f09f5ea5e0994c3e0f0f0fd18e61f503fc5620b543fc13f5551179787c783e1e1e1e09f8aa03fd361f2b1)
private def box40 : Box := ((74,⟨[61, 73, 383, 262111, 524287, 570991, 1572607],[1],162259319833538559164499310319361,108,1572608⟩),PP77ShapeBook.unpack 45 0x8ff23fd3e5e2a791fe5190ff4997d0ffbd82c5bf134f90c9e89f927e3590d493f078787f6661e1f3349843)
private def box41 : Box := ((75,⟨[61, 73, 383, 6143, 262111, 524287, 570991],[1],633825871140995410135856741889,100,570992⟩),PP77ShapeBook.unpack 66 0xd1f8be3c0ff1efe2d0ff23fc3fa1f6b0f0f0f0fc182f6f17d3e49f927e9f2d80bfbb5197b7a790ff127e89f83ac6fa1fe89809e8)
private def box42 : Box := ((75,⟨[61, 73, 127, 383, 6143, 262111, 524287, 863231],[],40564879804005025957004103623941,106,863232⟩),PP77ShapeBook.unpack 35 0xff0f87c1f51d81ff9b503fc1f0fe81fe1b021f0f0fd580c3e1e1f1581fe559)
private def box43 : Box := ((75,⟨[61, 73, 127, 281, 383, 6143, 262111, 1048573],[1],79228297090077644943748525467,97,1048574⟩),PP77ShapeBook.unpack 35 0x91f8bedfd08ff25fc3e1f50f03fca8b05885e112fe00)
private def box44 : Box := ((76,⟨[61, 73, 127, 281, 383, 6143, 262111, 524287],[1],39614186324142943061306254473,96,524288⟩),PP77ShapeBook.unpack 82 0x36fe4dfa72f05c130f878787b6c065b03ff261eab0f04fc0ff0f8ac55281fe07f827e2aa21e1e1e1fdd487827e04fcaa201fe90f0f0fa87c43ea1e1f158a683272f9789e)
private def box45 : Box := ((76,⟨[61, 73, 127, 281, 383, 6143, 524221],[1],151116128214378737467269,78,524222⟩),PP77ShapeBook.unpack 57 0x8bfc2649f972e13fe6e5e5f1f07d3c5e4f87cb9acbe032f2fa793ca0c87d43c0ff5287d43cf61f52187d43e1b517)
private def box46 : Box := ((77,⟨[61, 73, 127, 281, 383, 6143, 8191, 131071],[1],309485240498494660780103529,89,131072⟩),PP77ShapeBook.unpack 105 0xacfc26534188781fe1e1e1e1f079eca1e0df83baa07f83fe287c1e07fa809f8aa5103fd53a364fc3c3c3e69c2d5c13ff87c3e0f81fe9b078781fe220fa8ac8bfa2fe12ff0321a1fe5f17c80e4b813cbe6f41fe2e)
private def box47 : Box := ((77,⟨[73, 127, 281, 383, 6143, 8191, 499711],[1],19342936398098248269281949,85,499712⟩),PP77ShapeBook.unpack 79 0x113f27fc8ff0f90c89f92fe5f0582c93f00ff2b7a9647f882db89f2f87d4664f17d464f37b2d261e1e1fcd878787c9b0f0f0f87f4861e1f0f0f0fb4c64861e1e07fea8bdbd3c66dc)
private def box48 : Box := ((77,⟨[61, 73, 281, 383, 6143, 8191, 195071],[],1208929746763281810358109,81,195072⟩),PP77ShapeBook.unpack 58 0x3fc3e1f0f81fe5500c09f81fe07fcec0ffd343e07fa8ae4d61f0f81fe07fa90d221f21890c0ff0fdaf5f61e1e1f018c8782fe7b049643)
private def box49 : Box := ((77,⟨[61, 73, 127, 281, 383, 6143, 262111],[1],75558208241178863983479,77,262112⟩),PP77ShapeBook.unpack 73 0x25fe0f0f98651f93fe9f48fc97f0bd8ff8f27db8e32f29f6a21847f94b945d42647f972f91fe4f28c4b21b094d064dfa7809e2b0)
private def box50 : Box := ((77,⟨[61, 73, 127, 281, 383, 6143, 8191, 524287],[1],1237948045603026376669271913,91,524288⟩),PP77ShapeBook.unpack 44 0x51fb37e9f0f81fea2aa9f23fdba793c5f6597886432190c3d265f0f0f03fd549ec7f8bb2c0)
private def box51 : Box := ((75,⟨[127, 281, 6143, 9343, 98047, 131071, 499711],[1],10141241275277934213303900904011,104,499712⟩),PP77ShapeBook.unpack 62 0x26fd27f0f0f88c061f0f8561f03fc56aa8b0ac3ea1e07fb4c0ff01fe2b0fad62a26fe3f434e4323fcdf0d87c3e05884f44c5cbe50)
private def box52 : Box := ((76,⟨[61, 127, 281, 6143, 9343, 98047, 131071],[1],1237946968931950641493859361,91,131072⟩),PP77ShapeBook.unpack 90 0x28fc3c0ff04fd440ff2843cf6a1f0f827e09f93607f8ac3e1e09f97441e1e1f501878798c3e0f03fd45628787c43c3c3c3c0ff088264ff927e430f9ac0647fa27e2fbee65bc17802f0)
private def box53 : Box := ((77,⟨[61, 127, 383, 6143, 9343, 107903],[],4722433346055380637379,73,107904⟩),PP77ShapeBook.unpack 35 0xf0f87c3c3e09f80ff344961e1f07c86a1e1f2d87c43c3c3e01878781ffa315)
private def box54 : Box := ((77,⟨[61, 383, 6143, 13487, 18541],[],9223393958541945271,64,18542⟩),PP77ShapeBook.unpack 43 0x13f0f8787c1e07f98c9b027e09fa821f0fa8ae40ff0f87e46413f141f190f0f93721ec3)
private def box55 : Box := ((76,⟨[383, 15493, 24571, 82051],[1],9223492165839583329,64,82052⟩),PP77ShapeBook.unpack 73 0x11fe2b05fc87fa8623fc55e2f9447f88d93f25fd0ff4f18ed43fc93f51843fd46f2fa93e87f97d8d4bea4f0cc93f91191fe49f93c2f09793d2a9e5f3b)
private def box56 : Box := ((78,⟨[61, 73, 127, 281, 383, 6143, 8191],[1],2361203015911182952599,72,8192⟩),PP77ShapeBook.unpack 74 0x477e07fa87ce621b09a967e0b487c564307c3e661fd0fcec065317d3d45f23fc45e28c8304fe570b111827ff0f87f2621e1f6988787c3e07f87c46c315160bffc1bff91fe9c2e)
private def box57 : Box := ((78,⟨[61, 127, 281, 383, 6143, 9343],[1],36894352434359432799,66,9344⟩),PP77ShapeBook.unpack 47 0x8bf87f413f05fc0fc80ca21f04fc158c87cc721e1e1f03fc1f6b90f31a1fe07f9561e1f07c03098a6a3)
private def box58 : Box := ((78,⟨[61, 73, 127, 383, 6143, 13487],[],4611945708950022901,63,13488⟩),PP77ShapeBook.unpack 46 0xff0981fe07f937a1f6188781fe09facc3e09f8a0f856ab21f52587c3e0f03fc3e1e1e1f190fa80ce6435)
private def box59 : Box := ((78,⟨[61, 281, 383, 6143, 18541],[1],576504864465845619,60,18542⟩),PP77ShapeBook.unpack 38 0x20ff44fc9bf127fc432fa78943e432d97dd69f27867325f1956d4bc3e3687f94)
private def box60 : Box := ((72,⟨[127, 281, 9343, 1048573, 7995391, 25100287, 33548287],[1, 1],5444517990252997954869354079030497851811,133,33548288⟩),PP77ShapeBook.unpack 118 0x97f44fca3118c3fe8df9793e5c8ff4e32cbc09f87cbe19837b723fd3cbb41fea5e2f889bf143fc5e9cbccdf88bedea5e518a65927e4f8cc87f89e17cbede1797cbc0ff89aeca5f4f83fc0ff2e2a8dbe4f17cbe87f89e0bc5e5e5e5e1edb)
private def box61 : Box := ((72,⟨[127, 16381, 1048573, 7995391, 25100287, 42006127],[1, 1],42535297054136919367049877973910501217,126,42006128⟩),PP77ShapeBook.unpack 86 0x24fcbea5f52f83e5edea65f54fa97c5e1edcbe5f8993e87fc4d487fa1fe54f21fe4bf8bb0be5e5e87f927e0bc07c9e2de4bf89f1113cbc3e6e47f91fe552f2fccebf53cbe035)
private def box62 : Box := ((73,⟨[127, 281, 383, 9343, 16381, 1048573, 15990781],[1, 1],81129640772551841749022230455867,107,15990782⟩),PP77ShapeBook.unpack 63 0x91fb1fe5f6f327e05f54f0a27f47f9718ff127f1f2a7d382f23fc5e2f54dbf4be09f823d36df111fe5f4f8b2065e5e43)
private def box63 : Box := ((74,⟨[61, 127, 281, 383, 9343, 16381, 6291437],[1],618970055373237327130901721,90,6291438⟩),PP77ShapeBook.unpack 91 0xaff6fb7c8ff2e427eaa322fe6eadca47fa27e07faec54f1147fc5d56647f84bea600c49fa7cbc4b05c89ff8f97d545372a19a93fe25927e24fcb197809d4497f14bd3d4a)
private def box64 : Box := ((74,⟨[127, 281, 383, 9343, 16381, 1048573, 7995391],[1, 1],40564822923038846104737260812137,106,7995392⟩),PP77ShapeBook.unpack 77 0xc9f91feb9b2f2f2facd3c3c8ff5518264bf94d065e5f14f2f43fc3e7b943fe3e2f6f152f2f98e5e5f54f2f6fa6d3ea354f87d032f97d3ea678f9782feadf523fcb97921f832f2197c7)
private def box65 : Box := ((75,⟨[61, 127, 281, 9343, 16381, 524287, 1568767],[1, 1],633825637883192730516539063337,100,1568768⟩),PP77ShapeBook.unpack 104 0x21fe89fa93f25947e2bb5524fd517f2f946113091feb1fdd8bc24fc3ea1e1e1f7b2f93e0f87cacbc2f10d0ff54f6317c8ff2f91fea2f97c5bc4f01978791fe5e0bd3f9e5f6e0797d0323fc48ff17f769f179bd0ff3ac)
private def box66 : Box := ((75,⟨[61, 127, 281, 383, 9343, 16381, 1048573],[1, 1],309485076878087589761272827,89,1048574⟩),PP77ShapeBook.unpack 55 0x32fe1384fc13f0bc93fd5af51a78beb5d8ff5029a7ebcbe2fcedf4e9e1f23fcbca3137e2e07fa950ffa985cbebb7a7)
private def box67 : Box := ((75,⟨[127, 281, 9343, 16381, 524287, 1495231],[1, 1],9903525281452626564109236381,94,1495232⟩),PP77ShapeBook.unpack 40 0x8ff6f91fe5ca87f88ff44fd365f50ac5a607f95d3c9e5f4f2f4f6f8b4f2f93e93f2f758)
private def box68 : Box := ((76,⟨[61, 127, 281, 383, 9343, 16381, 524287],[1, 1],154742686013450573468102313,88,524288⟩),PP77ShapeBook.unpack 86 0x12bf87fc4b23fd93f0bc093f17a99785513f2f97c9d534f51c793ecdfaee96c93f579be2e6e29fc5f63fe2687f97d408f584fd549c8ff5170132f8e5341a8d3c5e)
private def box69 : Box := ((76,⟨[61, 127, 281, 383, 9343, 16381, 786431],[1],77371392198194212929873123,87,786432⟩),PP77ShapeBook.unpack 14 0x117f0f9980c3e04fc3d86435517)
private def box70 : Box := ((73,⟨[281, 383, 9343, 31231, 48767, 131071, 524287, 1048447],[1],85070685919583647633181692149566978997,127,1048448⟩),PP77ShapeBook.unpack 85 0x46fcbe5e5e8bf845f09364df81fe5f53d2f81849f8565f01ecca25fd13f11ff5323fda7f5188ff105127e44fc06ecbe397d3c2fc90c1eab96f81fe630dca799f0)
private def box71 : Box := ((75,⟨[281, 383, 8191, 9343, 31231, 48767, 131071],[1],1267655630696039616390794084043,101,131072⟩),PP77ShapeBook.unpack 62 0xa7f2f9787d0ff371360f87d4b7251fe87c3cf61e1fd186c3ea030f8c87c3e9350184d0ff44fcbe5f53521fe12f0f0f0fcd93cce43018ec0603)
private def box72 : Box := ((75,⟨[127, 8191, 9343, 31231, 98047, 107903],[1],2475911365317619597034690691,92,107904⟩),PP77ShapeBook.unpack 89 0x4dfa47e5f27d3ea9e01fea21a2fea3555146fc43e1f5ed43e2a1f0f0f90c1e1e1f150f81fed94d97dbe4bf81fe2227ea5e9b11348cbe9f27801ef3127f29f6fbad134fbad1357)
private def box73 : Box := ((76,⟨[127, 383, 8191, 9343, 31231, 53951],[1],4835768889962112077916483,83,53952⟩),PP77ShapeBook.unpack 95 0x4bfa37e27fc0927e5f47d0ff6ec9e15e0147eaa4ff978be1e1ef32f93cbaaa883c3e1e1e1e1e1e1e1e09f8512fe1e1e1f0787c0ff4981e930dc87becbe9f11980ec07f8be265e)
private def box74 : Box := ((76,⟨[127, 281, 8191, 9343, 31231, 98047],[1, 1],19343236804933628539523871,85,98048⟩),PP77ShapeBook.unpack 62 0x1be1363fc93f227fa49f92fe1f15896c964b23fd73eb21431465f11fe5e08ff2f91fe8bfa7ca05d5f2f13d0ffb1c4d3c9f4e5e)
private def box75 : Box := ((77,⟨[127, 281, 383, 8191, 9343, 31231],[1, 1],75560289415174148425119,77,31232⟩),PP77ShapeBook.unpack 79 0x22fecffa7d28fc8ff2ee272aaaaa5e5f5d976023f25fc2927e07f8b801feb38309893f101a1fe89f81430bc534197d0ff0f0f87bed1663fc5f4fdda78be26)
private def box76 : Box := ((77,⟨[61, 127, 281, 383, 9343, 16381],[1, 1],295148813557174931799,69,16382⟩),PP77ShapeBook.unpack 77 0x1aff23fc3fb323324fca1e1f1517cbe1e5ede5e9f89a79b9709a27e8ff8a7a9793e2f6cc2f80ff19aa7a8cb9704fc12d7687f943e3d94cbc3e4316f03fc43c0ff2cc43)
private def box77 : Box := ((76,⟨[61, 383, 13487, 16381, 74167],[1],295154539663716859677,69,74168⟩),PP77ShapeBook.unpack 60 0xbe47f92fe1e1f00c3e4d87d40ff0781fe0d88787c561e1f0f0f0f7d878787c562fa1fe54f2f8ac3e07f8cad65dfa58787e43c3e1589e)
private def box78 : Box := ((72,⟨[383, 13487, 18541, 31231, 131071, 524287, 2096893],[1],332307027602624895674442632014645221,119,2096894⟩),PP77ShapeBook.unpack 59 0x24fc0ff507c3fba207fa8ad6689fa7c8ff28c5e493f03fda287fa0ff43fcbf24ed116f52acbcbcbc93f46fd4545be8f0546)
private def box79 : Box := ((73,⟨[383, 13487, 18541, 31231, 131071, 524287, 1048447],[1],166153593039267747088278874605360759,118,1048448⟩),PP77ShapeBook.unpack 49 0x137e132fa2cbcbc3f130781fe503fc5b0f99b27e5e8ff888c0ff2a6e2647fc7c22785b0f92c86dea87fbec069f2)
private def box80 : Box := ((74,⟨[383, 8191, 13487, 18541, 31231, 131071, 524287],[1],1298076183712330824924953060948727,111,524288⟩),PP77ShapeBook.unpack 72 0x9bf0f0f87a4c961f03ff262b03fc32a1383fcbeb649f97a3fe5f43e1581fea4b2197c9e23fd3e4f5279ba6c065e6f8787d26a23fd8ff6ccbe5e07b0cbdbc9e1e1e1f4b)
private def box81 : Box := ((77,⟨[61, 73, 127, 383, 13487, 16381],[1],36894814907200223901,66,16382⟩),PP77ShapeBook.unpack 65 0x28fc3c3e4b0f03fd55617f049f87827ebad310f0fe8e52647f97d8ff15007c1f6ac3e1f4580c3c0ff0f90e413f21a4861f22c265f27eec5e)
private def box82 : Box := ((77,⟨[61, 383, 8191, 13487, 18541],[1],36895077281987826981,66,18542⟩),PP77ShapeBook.unpack 68 0x17c93f2f2f978bc0bf87d5a6130f03fc0ff03fe5440f8787cd3110f03fde61f1590e4bcbcbcbe0603fc3c3c3ea232f2fcc9783c3c3e1fd0f80c1e09fb6e49643)
private def box83 : Box := ((76,⟨[281, 383, 15493, 16381, 28031],[1],590301646421602732059,70,28032⟩),PP77ShapeBook.unpack 59 0x227e07feacb2fe49f87f668ff127ea32fa744d13f297e423fcbe47f8b913f55737aec66432181fe48ac3e434581fea1f15a8787e8c)
private def box84 : Box := ((75,⟨[281, 16381, 18541, 31231, 98047],[1, 1],604471343823265719161241,80,98048⟩),PP77ShapeBook.unpack 68 0x17d17f156fb1fe1e9e5093f525cccbc3cbdc623fc8ff21fea1f0787c4165f6fd4c3e2a5e11fe49faa87de731e9f23fdb89e13e5f90f0f0facd165e43)
private def box85 : Box := ((77,⟨[61, 281, 383, 16381, 18541],[1, 1],4611945068280164619,63,18542⟩),PP77ShapeBook.unpack 70 0x4f91fe47f8787d8605c4c265e49f87c3c3c0ff08e43c3e9b90f8787c46430f0f8787e444bd3e1e1f50f87cf62430f9dc4cbe1e1f10f0f81fe07fe81fe503ea1f0ee486)
private def box86 : Box := ((78,⟨[73, 281, 383, 8191, 15493],[1, 1],2306088837285937101,62,15494⟩),PP77ShapeBook.unpack 96 0xbe4df84c1bf23fe44bede250fce80d3ec7f95f2188c5e4f87c1e1e632fb7cbe47fa7c8ff6f37dbeb531795369e0bc9e5e5e87fb4d8ff523fd48ff4fa87d4365e17c5bcbc5617c8ff0f0f0f0f936198bcbdc65e)
private def box87 : Box := ((78,⟨[61, 73, 127, 383, 8191, 13487],[1],18448533600200050911,65,13488⟩),PP77ShapeBook.unpack 43 0x9bf43fd43e1f0f83c3ea596c3c3c3e61a7b7a1fe1edb23fc1f23fcbe26e3097c4bd3dc60994cade)
private def box88 : Box := ((79,⟨[61, 73, 127, 281, 383, 6143],[1],288267978990499689,59,6144⟩),PP77ShapeBook.unpack 56 0x1a7f0994d0689f93fe85cec93f0f0f9d88ff2f97946b1a783c3c0ff0c866078787c6c13ffa27e0f0f0f0f0fc8a27e1270a3)
private def box89 : Box := ((77,⟨[73, 281, 487, 73091],[1],562958554705791,50,73092⟩),PP77ShapeBook.unpack 44 0x237e47f927e294650f8ac5625fcb91fe23fc44447f893f0fb66aaa26f4f47a7a7dbe2e)
private def box90 : Box := ((76,⟨[73, 281, 487, 1523, 16381, 131071],[1, 1],75558042936954160673319,77,131072⟩),PP77ShapeBook.unpack 101 0x1c9f9781fe5f2f8f023fc97f27d49c165f5d17f3187d4869e5f8f18ff117c90ff44fd1bf2f882fa72f227ea328c5e0f8797c4a224fcbe1f4f2f2f84665e5f632f6f0f71a7d3cbcbc93f28bc5f732e5cbe5f158b7a7ea7)
private def box91 : Box := ((77,⟨[73, 281, 487, 8191, 36551],[1],2305943746943176941,62,36552⟩),PP77ShapeBook.unpack 45 0x4bf81fe09f87d5a64b0f83e07f92433981fe07faa887ce621e1e1e1e1e1e6345878787cb625e1e1e1f3190c)
private def box92 : Box := ((77,⟨[73, 281, 1523, 8191, 15583],[1, 1],9223435450461659211,64,15584⟩),PP77ShapeBook.unpack 48 0x49f91fe9f2f1b972f88ad0ff6e9f8fb7c13f29785e1e1f2cc13f17dbb7849edea65f2f86cbcbea65e5e5ecb)
private def box93 : Box := ((78,⟨[73, 281, 487, 9137],[1],70374633188037,47,9138⟩),PP77ShapeBook.unpack 78 0x23fc0ff0f87cccaa4ff83e5c3e5f2fa8797281fe15581fe07fcac3e43496cb61f0f0f887878787cb6aa5f2f87c3c3c3e1e07fb5406a5f497d0ff23fd36b232978bc3e9f198bc)
private def box94 : Box := ((78,⟨[281, 487, 1523, 9343],[1, 1],4503987391465179,53,9344⟩),PP77ShapeBook.unpack 80 0x47f87c5e07fa9acbc47fa7c97f091fe1e5e5e0b05e17d493f51b27e0b0facc061f9b23fd65961791fe07f927e5f17cbe9cb8049f8c87c3fa1e1e1e1e1e1f2d96d165e1f9185e)
private def box95 : Box := ((78,⟨[73, 281, 487, 6091],[1, 1],140741564216373,48,6092⟩),PP77ShapeBook.unpack 89 0x33fe49f8be5f7317d384bfa7c9e232f8be103fd44bc5e04cbe07f9752fa997cbf07fd4d3e22f0787b72f2fc788c49f81fe5514f97d1371c78f24fc93fb9ac0cbe563fc8ff01fe2f9d9807734f127)
private def box96 : Box := ((78,⟨[73, 281, 487, 1523, 8191],[1, 1],288250854416660979,59,8192⟩),PP77ShapeBook.unpack 66 0x12fe1327fd3e3d54a649f9724fd97f093f0bea30a9f71987c93f511f43e9f131997c332e89f827e50f96e5161f0f87bcc3e430f0f8ad5b8d9069e)
private def box97 : Box := ((79,⟨[73, 127, 487, 3371],[1, 1],35203831011171,46,3372⟩),PP77ShapeBook.unpack 80 0x5f0f8781fe21f0ac3c3e1f04ff40ff0787c0ff68150f87c3e1e1e1f56983e1f50f0f0f96d21e1f0f83c13f6d916a430f81fe550f499797d4cbcbe5f6f91ff2178bea317b7a7)
private def box98 : Box := ((75,⟨[73, 761, 1951, 6143, 131071, 143743],[1],9671481315265363295742627,84,143744⟩),PP77ShapeBook.unpack 81 0x49f91fe07fa7d4bf40ff03fc0fe0ca25f45fd68ffbd8bea5f6f9722608ffdd2f193fa5a37e0b127e44cc9f90e9687f91fe87f83c3c3eafb0f2f91fe2b32c862f2faed9807713)
private def box99 : Box := ((74,⟨[73, 761, 1123, 1951, 16381, 16777183],[1, 1],77371252496798024704463631,87,16777184⟩),PP77ShapeBook.unpack 100 0x117f51a3fe1fd2f54d9ff43fca25fc8ff1550ff69ea79789a7c5e23fcbf5c1f2f17951ff028c9e1f2f15f23fda4f2f9711fe5f51a91fe4f5727fca32f04ebb32fd4cbdbb1ffb3b9a70f97d397a72fb1b7e397)
private def box100 : Box := ((75,⟨[761, 1123, 1951, 8191, 28031, 131071],[1],38686388666438642919472833,86,131072⟩),PP77ShapeBook.unpack 96 0x47f927e1e1e1f10f0faea1fe4bfca27e89f97d43c3e3249f97d93f54f23fd4be8e523fc5652c97c5ede17d4bca2192fe1f0787aad43e21b6f2f8665e03c3c3c3c3ea03dd91fe1e1e1f50f03fc9b17e86518e3)
private def box101 : Box := ((76,⟨[73, 761, 1123, 1951, 16381],[1, 1],4611695091887477457,63,16382⟩),PP77ShapeBook.unpack 75 0x89fa37e1323fcabcdf8b8b52f8bcbcbea9e5d13fa5fc93f15a1fe0c72f0cd0ff13a7a7b72f2fce9f23fd13fd2a13f2e47fa8cbc4fa7589dccbcade4f2e5c3e25ea6a3)
private def box102 : Box := ((77,⟨[761, 1123, 1951, 9343],[1, 1],36031609660962627,56,9344⟩),PP77ShapeBook.unpack 89 0x2f97c8ff23fd4647fa797c7837c93f63fc1e1f15889fa97c411fe49f9397838f4bf132f11fe47f81fe17813f0bc5e17d0ff24fc2a3af888ff17db9bc1faf04fc452f27a3d4643)
private def box103 : Box := ((78,⟨[73, 761, 1123, 1951],[1, 1],281527079658597,49,1952⟩),PP77ShapeBook.unpack 111 0x527e9f23fc2647fb1fe84fc86a87f9c609e4f2781fe47fa927e1f10f4be9f4785e0bc47f898c3e0609f94cbe87fa27e0343fd17f51fe117f08be512bb23fc865f83fc2bc1797ce32f8665f4197c332f2f2f8f8bc3fde87faa8cdbd0b)
private def box104 : Box := ((80,⟨[73, 127, 281, 487],[1, 1, 1],8803568538243,44,488⟩),PP77ShapeBook.unpack 70 0x23e8ff937ea47fb1fe4bfa8797c5d63e4f978919209f90c5f23fc1e1e1f10d3c2f5187db60b17a7c5ea30993fe1f25ee81fe5018ed3c14d070b4f51827ff)
private def box105 : Box := ((80,⟨[61, 73, 127, 281, 383],[1, 1],140778762326469,48,384⟩),PP77ShapeBook.unpack 69 0x21fe1346fd13f29a0c8ff0f0f0f87c1e1f0fb6c41e1e07f87c3c3e2b0459be1e1e1e07f925e85827ff44fc17ffa8dbe49f83c3c3c3eb62f13e47f85cbc9c9ecb)
private def box106 : Box := ((81,⟨[61, 73, 127, 281],[1, 1, 1],1102705710129,41,282⟩),PP77ShapeBook.unpack 59 0x127e1329a791fe8303fc3e1f03fd43c3e21887c13fd318ae43c3c3c3e9b2183c3ed65e5e5f5219780cbcbcbe9e9e1e1e1f0f87c3e0180c3c3e36a5e)
private def box107 : Box := ((77,⟨[73, 127, 431, 487, 8191, 9007],[],36896317639341713983,66,9008⟩),PP77ShapeBook.unpack 62 0x4fc0ff04fd443e09faaa8a8787c3e1f0f0fbd9443ebb21f5d03fc0ff0183d5607f827e1e1f5b3d87ead161f0f6196c3c3e0f0f0fb6f561f0f9ad436)
private def box108 : Box := ((76,⟨[127, 487, 751, 1723, 8191, 28031],[],4722440962315802806669,73,28032⟩),PP77ShapeBook.unpack 58 0x1f03fc3c3ed30f90c1e1f0fe0c3e09f81fe0fee8804fc41bf013f30c43cf632730f8860f6187f43c3c3c3ea07f80ff510cb61b)
private def box109 : Box := ((77,⟨[73, 127, 487, 751, 1723, 6143],[],9223471186462487371,64,6144⟩),PP77ShapeBook.unpack 58 0x27e1f0f0f03fc63503fc3c0ff0fa6e4b61fd6d87c13f04fc280ff027e9009f8027e07f9407fb4c416438d878787c654b643)
private def box110 : Box := ((77,⟨[73, 127, 487, 751, 1723, 8191],[1],36895386206241690081,66,8192⟩),PP77ShapeBook.unpack 46 0x4df84c3e1e1e1f0f8161f02c3c3e3607f87c0ff0f0f0f0f886b321a4c3e1f03ff43c3e0d878787a4d2643458bc)
private def box111 : Box := ((79,⟨[73, 127, 431, 487, 751],[1],1126748860429827,51,752⟩),PP77ShapeBook.unpack 60 0x9bf528fc3e2d947e2b26c17f2824fcb827e2812f51eec2653a591fecbfac27e22600f81fe5517cbc13c06)
private def box112 : Box := ((80,⟨[47, 73, 127, 431, 487],[1],70515574487619,47,488⟩),PP77ShapeBook.unpack 81 0x24fc3e07f84c3e1e1f0fc8787c3e7310f0f0f0f0f87c56a0f0f0f0f87878781fe5510787c3c3e1f5b5878787cd621e0ca61e1f0f827e081fe07fa87c56aa0b104fc3c3e09facce5566018ac)
private def box113 : Box := ((81,⟨[47, 61, 73, 127, 431],[1],8832546291057,44,432⟩),PP77ShapeBook.unpack 11 0x11fe13278787878787ce6)
private def box114 : Box := ((81,⟨[61, 73, 127, 563],[3],2209335639867,42,564⟩),PP77ShapeBook.unpack 1 0x0)
private def box115 : Box := ((81,⟨[61, 73, 127, 563],[1, 2],2209335639867,42,564⟩),PP77ShapeBook.unpack 1 0x27)
private def box116 : Box := ((81,⟨[61, 73, 127, 563],[1, 1, 1],2209335639867,42,564⟩),PP77ShapeBook.unpack 1 0x17)
private def box117 : Box := ((81,⟨[47, 61, 73, 127, 647],[],4419688670003,43,648⟩),PP77ShapeBook.unpack 1 0x0)
private def box118 : Box := ((81,⟨[61, 73, 127, 751],[4],8841266779077,44,752⟩),PP77ShapeBook.unpack 1 0x0)
private def box119 : Box := ((81,⟨[61, 73, 127, 751],[1, 3],8841266779077,44,752⟩),PP77ShapeBook.unpack 1 0x17)
private def box120 : Box := ((81,⟨[61, 73, 127, 751],[2, 2],8841266779077,44,752⟩),PP77ShapeBook.unpack 1 0x0)
private def box121 : Box := ((81,⟨[61, 73, 127, 751],[1, 1, 2],8841266779077,44,752⟩),PP77ShapeBook.unpack 1 0x17)
private def box122 : Box := ((81,⟨[61, 73, 127, 751],[1, 1, 1, 1],8841266779077,44,752⟩),PP77ShapeBook.unpack 1 0x17)
private def box123 : Box := ((81,⟨[47, 61, 73, 761],[3],1105177659489,41,762⟩),PP77ShapeBook.unpack 1 0x0)
private def box124 : Box := ((81,⟨[47, 61, 73, 761],[1, 2],1105177659489,41,762⟩),PP77ShapeBook.unpack 1 0x0)
private def box125 : Box := ((81,⟨[47, 61, 73, 761],[1, 1, 1],1105177659489,41,762⟩),PP77ShapeBook.unpack 1 0x0)
private def box126 : Box := ((81,⟨[47, 61, 73, 127, 863],[1],17685585728961,45,864⟩),PP77ShapeBook.unpack 1 0x0)
private def box127 : Box := ((81,⟨[47, 73, 127, 1097],[2],1105622070057,41,1098⟩),PP77ShapeBook.unpack 1 0x0)
private def box128 : Box := ((81,⟨[47, 73, 127, 1097],[1, 1],1105622070057,41,1098⟩),PP77ShapeBook.unpack 1 0x0)
private def box129 : Box := ((81,⟨[47, 61, 73, 127, 1151],[2],70762836062691,47,1152⟩),PP77ShapeBook.unpack 1 0x0)
private def box130 : Box := ((81,⟨[47, 61, 73, 127, 1151],[1, 1],70762836062691,47,1152⟩),PP77ShapeBook.unpack 1 0x0)
private def box131 : Box := ((81,⟨[47, 61, 73, 1523],[3],2211807589227,42,1524⟩),PP77ShapeBook.unpack 1 0x0)
private def box132 : Box := ((81,⟨[47, 61, 73, 1523],[1, 2],2211807589227,42,1524⟩),PP77ShapeBook.unpack 1 0x0)
private def box133 : Box := ((81,⟨[47, 61, 73, 1523],[1, 1, 1],2211807589227,42,1524⟩),PP77ShapeBook.unpack 1 0x0)
private def box134 : Box := ((81,⟨[47, 73, 127, 1951],[4],17697008138679,45,1952⟩),PP77ShapeBook.unpack 1 0x0)
private def box135 : Box := ((81,⟨[47, 73, 127, 1951],[1, 3],17697008138679,45,1952⟩),PP77ShapeBook.unpack 1 0x0)
private def box136 : Box := ((81,⟨[47, 73, 127, 1951],[2, 2],17697008138679,45,1952⟩),PP77ShapeBook.unpack 1 0x0)
private def box137 : Box := ((81,⟨[47, 73, 127, 1951],[1, 1, 2],17697008138679,45,1952⟩),PP77ShapeBook.unpack 1 0x0)
private def box138 : Box := ((81,⟨[47, 73, 127, 1951],[1, 1, 1, 1],17697008138679,45,1952⟩),PP77ShapeBook.unpack 1 0x0)
private def box139 : Box := ((81,⟨[47, 61, 73, 127, 2591],[],17699247826859,45,2592⟩),PP77ShapeBook.unpack 1 0x0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts0 : ((rowGood true box0 [] ∧ rowGood true box1 []) ∧ (rowGood true box2 [box1] ∧ (rowGood true box3 [] ∧ rowGood true box4 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts1 : ((rowGood true box5 [box2,box3,box4] ∧ (rowGood true box6 [] ∧ rowGood true box7 [])) ∧ (rowGood true box8 [] ∧ (rowGood true box9 [] ∧ rowGood true box10 [box9]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts2 : ((rowGood true box11 [box10] ∧ rowGood true box12 [box6]) ∧ (rowGood true box13 [box11] ∧ (rowGood true box14 [box5,box12,box7,box8,box13] ∧ rowGood true box15 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts3 : ((rowGood true box16 [box15] ∧ (rowGood true box17 [] ∧ rowGood true box18 [])) ∧ (rowGood true box19 [] ∧ (rowGood true box20 [] ∧ rowGood true box21 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts4 : ((rowGood true box22 [] ∧ (rowGood true box23 [] ∧ rowGood true box24 [box23])) ∧ (rowGood true box25 [box22] ∧ (rowGood true box26 [] ∧ rowGood true box27 [box25,box24]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts5 : ((rowGood true box28 [box20,box16,box18,box21,box17,box19] ∧ rowGood true box29 []) ∧ (rowGood true box30 [] ∧ (rowGood true box31 [] ∧ rowGood true box32 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts6 : ((rowGood true box33 [] ∧ (rowGood true box34 [] ∧ rowGood true box35 [box34])) ∧ (rowGood true box36 [] ∧ (rowGood true box37 [box36] ∧ rowGood true box38 [box35]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts7 : ((rowGood true box39 [box38,box37] ∧ rowGood true box40 []) ∧ (rowGood true box41 [box40] ∧ (rowGood true box42 [] ∧ rowGood true box43 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts8 : ((rowGood true box44 [box41,box42,box43] ∧ (rowGood true box45 [box39] ∧ rowGood true box46 [box29,box28,box27,box26,box30])) ∧ (rowGood true box47 [] ∧ (rowGood true box48 [] ∧ rowGood true box49 [box33,box45,box44]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts9 : ((rowGood true box50 [] ∧ (rowGood true box51 [] ∧ rowGood true box52 [box51])) ∧ (rowGood true box53 [] ∧ (rowGood true box54 [] ∧ rowGood true box55 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts10 : ((rowGood true box56 [box46,box31,box48,box32,box49,box47,box50] ∧ rowGood true box57 [box52,box53]) ∧ (rowGood true box58 [box54] ∧ (rowGood true box59 [] ∧ rowGood true box60 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts11 : ((rowGood true box61 [] ∧ (rowGood true box62 [] ∧ rowGood true box63 [])) ∧ (rowGood true box64 [box62,box60,box61] ∧ (rowGood true box65 [] ∧ rowGood true box66 [box63,box64]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts12 : ((rowGood true box67 [] ∧ rowGood true box68 [box66,box67,box65]) ∧ (rowGood true box69 [] ∧ (rowGood true box70 [] ∧ rowGood true box71 [box70]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts13 : ((rowGood true box72 [] ∧ (rowGood true box73 [] ∧ rowGood true box74 [box72])) ∧ (rowGood true box75 [box71,box73,box74] ∧ (rowGood true box76 [box68,box69] ∧ rowGood true box77 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts14 : ((rowGood true box78 [] ∧ (rowGood true box79 [box78] ∧ rowGood true box80 [box79])) ∧ (rowGood true box81 [box77] ∧ (rowGood true box82 [box80] ∧ rowGood true box83 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts15 : ((rowGood true box84 [] ∧ rowGood true box85 [box84]) ∧ (rowGood true box86 [box83] ∧ (rowGood true box87 [box81,box82] ∧ rowGood true box88 [box56,box57,box58,box55,box59]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts16 : ((rowGood true box89 [] ∧ (rowGood true box90 [] ∧ rowGood true box91 [])) ∧ (rowGood true box92 [] ∧ (rowGood true box93 [] ∧ rowGood true box94 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts17 : ((rowGood true box95 [box89] ∧ rowGood true box96 [box92,box90,box91]) ∧ (rowGood true box97 [] ∧ (rowGood true box98 [] ∧ rowGood true box99 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts18 : ((rowGood true box100 [] ∧ (rowGood true box101 [box99] ∧ rowGood true box102 [])) ∧ (rowGood true box103 [box98,box101,box100,box102] ∧ (rowGood true box104 [box95,box96,box93,box94,box97] ∧ rowGood true box105 [box88,box76,box75,box87,box86,box85]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts19 : ((rowGood true box106 [box105,box104,box103] ∧ (rowGood true box107 [] ∧ rowGood true box108 [])) ∧ (rowGood true box109 [] ∧ (rowGood true box110 [box108] ∧ rowGood true box111 [box109,box110]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts20 : ((rowGood true box112 [box107,box111] ∧ rowGood true box113 [box112]) ∧ (rowGood true box114 [] ∧ (rowGood true box115 [] ∧ rowGood true box116 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts21 : ((rowGood true box117 [] ∧ (rowGood true box118 [] ∧ rowGood true box119 [])) ∧ (rowGood true box120 [] ∧ (rowGood true box121 [] ∧ rowGood true box122 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts22 : ((rowGood true box123 [] ∧ rowGood true box124 []) ∧ (rowGood true box125 [] ∧ (rowGood true box126 [] ∧ rowGood true box127 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts23 : ((rowGood true box128 [] ∧ (rowGood true box129 [] ∧ rowGood true box130 [])) ∧ (rowGood true box131 [] ∧ (rowGood true box132 [] ∧ rowGood true box133 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts24 : ((rowGood true box134 [] ∧ (rowGood true box135 [] ∧ rowGood true box136 [])) ∧ (rowGood true box137 [] ∧ (rowGood true box138 [] ∧ rowGood true box139 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def ticket0 : Ticket true := giveRows box0 [] facts0.1.1
private def ticket1 : Ticket true := giveRows box1 [] facts0.1.2
private def ticket2 : Ticket true := giveRows box2 [ticket1] facts0.2.1
private def ticket3 : Ticket true := giveRows box3 [] facts0.2.2.1
private def ticket4 : Ticket true := giveRows box4 [] facts0.2.2.2
private def ticket5 : Ticket true := giveRows box5 [ticket2,ticket3,ticket4] facts1.1.1
private def ticket6 : Ticket true := giveRows box6 [] facts1.1.2.1
private def ticket7 : Ticket true := giveRows box7 [] facts1.1.2.2
private def ticket8 : Ticket true := giveRows box8 [] facts1.2.1
private def ticket9 : Ticket true := giveRows box9 [] facts1.2.2.1
private def ticket10 : Ticket true := giveRows box10 [ticket9] facts1.2.2.2
private def ticket11 : Ticket true := giveRows box11 [ticket10] facts2.1.1
private def ticket12 : Ticket true := giveRows box12 [ticket6] facts2.1.2
private def ticket13 : Ticket true := giveRows box13 [ticket11] facts2.2.1
private def ticket14 : Ticket true := giveRows box14 [ticket5,ticket12,ticket7,ticket8,ticket13] facts2.2.2.1
private def ticket15 : Ticket true := giveRows box15 [] facts2.2.2.2
private def ticket16 : Ticket true := giveRows box16 [ticket15] facts3.1.1
private def ticket17 : Ticket true := giveRows box17 [] facts3.1.2.1
private def ticket18 : Ticket true := giveRows box18 [] facts3.1.2.2
private def ticket19 : Ticket true := giveRows box19 [] facts3.2.1
private def ticket20 : Ticket true := giveRows box20 [] facts3.2.2.1
private def ticket21 : Ticket true := giveRows box21 [] facts3.2.2.2
private def ticket22 : Ticket true := giveRows box22 [] facts4.1.1
private def ticket23 : Ticket true := giveRows box23 [] facts4.1.2.1
private def ticket24 : Ticket true := giveRows box24 [ticket23] facts4.1.2.2
private def ticket25 : Ticket true := giveRows box25 [ticket22] facts4.2.1
private def ticket26 : Ticket true := giveRows box26 [] facts4.2.2.1
private def ticket27 : Ticket true := giveRows box27 [ticket25,ticket24] facts4.2.2.2
private def ticket28 : Ticket true := giveRows box28 [ticket20,ticket16,ticket18,ticket21,ticket17,ticket19] facts5.1.1
private def ticket29 : Ticket true := giveRows box29 [] facts5.1.2
private def ticket30 : Ticket true := giveRows box30 [] facts5.2.1
private def ticket31 : Ticket true := giveRows box31 [] facts5.2.2.1
private def ticket32 : Ticket true := giveRows box32 [] facts5.2.2.2
private def ticket33 : Ticket true := giveRows box33 [] facts6.1.1
private def ticket34 : Ticket true := giveRows box34 [] facts6.1.2.1
private def ticket35 : Ticket true := giveRows box35 [ticket34] facts6.1.2.2
private def ticket36 : Ticket true := giveRows box36 [] facts6.2.1
private def ticket37 : Ticket true := giveRows box37 [ticket36] facts6.2.2.1
private def ticket38 : Ticket true := giveRows box38 [ticket35] facts6.2.2.2
private def ticket39 : Ticket true := giveRows box39 [ticket38,ticket37] facts7.1.1
private def ticket40 : Ticket true := giveRows box40 [] facts7.1.2
private def ticket41 : Ticket true := giveRows box41 [ticket40] facts7.2.1
private def ticket42 : Ticket true := giveRows box42 [] facts7.2.2.1
private def ticket43 : Ticket true := giveRows box43 [] facts7.2.2.2
private def ticket44 : Ticket true := giveRows box44 [ticket41,ticket42,ticket43] facts8.1.1
private def ticket45 : Ticket true := giveRows box45 [ticket39] facts8.1.2.1
private def ticket46 : Ticket true := giveRows box46 [ticket29,ticket28,ticket27,ticket26,ticket30] facts8.1.2.2
private def ticket47 : Ticket true := giveRows box47 [] facts8.2.1
private def ticket48 : Ticket true := giveRows box48 [] facts8.2.2.1
private def ticket49 : Ticket true := giveRows box49 [ticket33,ticket45,ticket44] facts8.2.2.2
private def ticket50 : Ticket true := giveRows box50 [] facts9.1.1
private def ticket51 : Ticket true := giveRows box51 [] facts9.1.2.1
private def ticket52 : Ticket true := giveRows box52 [ticket51] facts9.1.2.2
private def ticket53 : Ticket true := giveRows box53 [] facts9.2.1
private def ticket54 : Ticket true := giveRows box54 [] facts9.2.2.1
private def ticket55 : Ticket true := giveRows box55 [] facts9.2.2.2
private def ticket56 : Ticket true := giveRows box56 [ticket46,ticket31,ticket48,ticket32,ticket49,ticket47,ticket50] facts10.1.1
private def ticket57 : Ticket true := giveRows box57 [ticket52,ticket53] facts10.1.2
private def ticket58 : Ticket true := giveRows box58 [ticket54] facts10.2.1
private def ticket59 : Ticket true := giveRows box59 [] facts10.2.2.1
private def ticket60 : Ticket true := giveRows box60 [] facts10.2.2.2
private def ticket61 : Ticket true := giveRows box61 [] facts11.1.1
private def ticket62 : Ticket true := giveRows box62 [] facts11.1.2.1
private def ticket63 : Ticket true := giveRows box63 [] facts11.1.2.2
private def ticket64 : Ticket true := giveRows box64 [ticket62,ticket60,ticket61] facts11.2.1
private def ticket65 : Ticket true := giveRows box65 [] facts11.2.2.1
private def ticket66 : Ticket true := giveRows box66 [ticket63,ticket64] facts11.2.2.2
private def ticket67 : Ticket true := giveRows box67 [] facts12.1.1
private def ticket68 : Ticket true := giveRows box68 [ticket66,ticket67,ticket65] facts12.1.2
private def ticket69 : Ticket true := giveRows box69 [] facts12.2.1
private def ticket70 : Ticket true := giveRows box70 [] facts12.2.2.1
private def ticket71 : Ticket true := giveRows box71 [ticket70] facts12.2.2.2
private def ticket72 : Ticket true := giveRows box72 [] facts13.1.1
private def ticket73 : Ticket true := giveRows box73 [] facts13.1.2.1
private def ticket74 : Ticket true := giveRows box74 [ticket72] facts13.1.2.2
private def ticket75 : Ticket true := giveRows box75 [ticket71,ticket73,ticket74] facts13.2.1
private def ticket76 : Ticket true := giveRows box76 [ticket68,ticket69] facts13.2.2.1
private def ticket77 : Ticket true := giveRows box77 [] facts13.2.2.2
private def ticket78 : Ticket true := giveRows box78 [] facts14.1.1
private def ticket79 : Ticket true := giveRows box79 [ticket78] facts14.1.2.1
private def ticket80 : Ticket true := giveRows box80 [ticket79] facts14.1.2.2
private def ticket81 : Ticket true := giveRows box81 [ticket77] facts14.2.1
private def ticket82 : Ticket true := giveRows box82 [ticket80] facts14.2.2.1
private def ticket83 : Ticket true := giveRows box83 [] facts14.2.2.2
private def ticket84 : Ticket true := giveRows box84 [] facts15.1.1
private def ticket85 : Ticket true := giveRows box85 [ticket84] facts15.1.2
private def ticket86 : Ticket true := giveRows box86 [ticket83] facts15.2.1
private def ticket87 : Ticket true := giveRows box87 [ticket81,ticket82] facts15.2.2.1
private def ticket88 : Ticket true := giveRows box88 [ticket56,ticket57,ticket58,ticket55,ticket59] facts15.2.2.2
private def ticket89 : Ticket true := giveRows box89 [] facts16.1.1
private def ticket90 : Ticket true := giveRows box90 [] facts16.1.2.1
private def ticket91 : Ticket true := giveRows box91 [] facts16.1.2.2
private def ticket92 : Ticket true := giveRows box92 [] facts16.2.1
private def ticket93 : Ticket true := giveRows box93 [] facts16.2.2.1
private def ticket94 : Ticket true := giveRows box94 [] facts16.2.2.2
private def ticket95 : Ticket true := giveRows box95 [ticket89] facts17.1.1
private def ticket96 : Ticket true := giveRows box96 [ticket92,ticket90,ticket91] facts17.1.2
private def ticket97 : Ticket true := giveRows box97 [] facts17.2.1
private def ticket98 : Ticket true := giveRows box98 [] facts17.2.2.1
private def ticket99 : Ticket true := giveRows box99 [] facts17.2.2.2
private def ticket100 : Ticket true := giveRows box100 [] facts18.1.1
private def ticket101 : Ticket true := giveRows box101 [ticket99] facts18.1.2.1
private def ticket102 : Ticket true := giveRows box102 [] facts18.1.2.2
private def ticket103 : Ticket true := giveRows box103 [ticket98,ticket101,ticket100,ticket102] facts18.2.1
private def ticket104 : Ticket true := giveRows box104 [ticket95,ticket96,ticket93,ticket94,ticket97] facts18.2.2.1
private def ticket105 : Ticket true := giveRows box105 [ticket88,ticket76,ticket75,ticket87,ticket86,ticket85] facts18.2.2.2
private def ticket106 : Ticket true := giveRows box106 [ticket105,ticket104,ticket103] facts19.1.1
private def ticket107 : Ticket true := giveRows box107 [] facts19.1.2.1
private def ticket108 : Ticket true := giveRows box108 [] facts19.1.2.2
private def ticket109 : Ticket true := giveRows box109 [] facts19.2.1
private def ticket110 : Ticket true := giveRows box110 [ticket108] facts19.2.2.1
private def ticket111 : Ticket true := giveRows box111 [ticket109,ticket110] facts19.2.2.2
private def ticket112 : Ticket true := giveRows box112 [ticket107,ticket111] facts20.1.1
private def ticket113 : Ticket true := giveRows box113 [ticket112] facts20.1.2
private def ticket114 : Ticket true := giveRows box114 [] facts20.2.1
private def ticket115 : Ticket true := giveRows box115 [] facts20.2.2.1
private def ticket116 : Ticket true := giveRows box116 [] facts20.2.2.2
private def ticket117 : Ticket true := giveRows box117 [] facts21.1.1
private def ticket118 : Ticket true := giveRows box118 [] facts21.1.2.1
private def ticket119 : Ticket true := giveRows box119 [] facts21.1.2.2
private def ticket120 : Ticket true := giveRows box120 [] facts21.2.1
private def ticket121 : Ticket true := giveRows box121 [] facts21.2.2.1
private def ticket122 : Ticket true := giveRows box122 [] facts21.2.2.2
private def ticket123 : Ticket true := giveRows box123 [] facts22.1.1
private def ticket124 : Ticket true := giveRows box124 [] facts22.1.2
private def ticket125 : Ticket true := giveRows box125 [] facts22.2.1
private def ticket126 : Ticket true := giveRows box126 [] facts22.2.2.1
private def ticket127 : Ticket true := giveRows box127 [] facts22.2.2.2
private def ticket128 : Ticket true := giveRows box128 [] facts23.1.1
private def ticket129 : Ticket true := giveRows box129 [] facts23.1.2.1
private def ticket130 : Ticket true := giveRows box130 [] facts23.1.2.2
private def ticket131 : Ticket true := giveRows box131 [] facts23.2.1
private def ticket132 : Ticket true := giveRows box132 [] facts23.2.2.1
private def ticket133 : Ticket true := giveRows box133 [] facts23.2.2.2
private def ticket134 : Ticket true := giveRows box134 [] facts24.1.1
private def ticket135 : Ticket true := giveRows box135 [] facts24.1.2.1
private def ticket136 : Ticket true := giveRows box136 [] facts24.1.2.2
private def ticket137 : Ticket true := giveRows box137 [] facts24.2.1
private def ticket138 : Ticket true := giveRows box138 [] facts24.2.2.1
private def ticket139 : Ticket true := giveRows box139 [] facts24.2.2.2

theorem checked0 : Closed true (81,(⟨[61, 73, 127, 281],[3],1102705710129,41,282⟩ : Node)) := ticket0.property
theorem checked1 : Closed true (81,(⟨[61, 73, 127, 281],[1, 2],1102705710129,41,282⟩ : Node)) := ticket14.property
theorem checked2 : Closed true (81,(⟨[61, 73, 127, 281],[1, 1, 1],1102705710129,41,282⟩ : Node)) := ticket106.property
theorem checked3 : Closed true (81,(⟨[47, 61, 73, 127, 431],[1],8832546291057,44,432⟩ : Node)) := ticket113.property
theorem checked4 : Closed true (81,(⟨[61, 73, 127, 563],[3],2209335639867,42,564⟩ : Node)) := ticket114.property
theorem checked5 : Closed true (81,(⟨[61, 73, 127, 563],[1, 2],2209335639867,42,564⟩ : Node)) := ticket115.property
theorem checked6 : Closed true (81,(⟨[61, 73, 127, 563],[1, 1, 1],2209335639867,42,564⟩ : Node)) := ticket116.property
theorem checked7 : Closed true (81,(⟨[47, 61, 73, 127, 647],[],4419688670003,43,648⟩ : Node)) := ticket117.property
theorem checked8 : Closed true (81,(⟨[61, 73, 127, 751],[4],8841266779077,44,752⟩ : Node)) := ticket118.property
theorem checked9 : Closed true (81,(⟨[61, 73, 127, 751],[1, 3],8841266779077,44,752⟩ : Node)) := ticket119.property
theorem checked10 : Closed true (81,(⟨[61, 73, 127, 751],[2, 2],8841266779077,44,752⟩ : Node)) := ticket120.property
theorem checked11 : Closed true (81,(⟨[61, 73, 127, 751],[1, 1, 2],8841266779077,44,752⟩ : Node)) := ticket121.property
theorem checked12 : Closed true (81,(⟨[61, 73, 127, 751],[1, 1, 1, 1],8841266779077,44,752⟩ : Node)) := ticket122.property
theorem checked13 : Closed true (81,(⟨[47, 61, 73, 761],[3],1105177659489,41,762⟩ : Node)) := ticket123.property
theorem checked14 : Closed true (81,(⟨[47, 61, 73, 761],[1, 2],1105177659489,41,762⟩ : Node)) := ticket124.property
theorem checked15 : Closed true (81,(⟨[47, 61, 73, 761],[1, 1, 1],1105177659489,41,762⟩ : Node)) := ticket125.property
theorem checked16 : Closed true (81,(⟨[47, 61, 73, 127, 863],[1],17685585728961,45,864⟩ : Node)) := ticket126.property
theorem checked17 : Closed true (81,(⟨[47, 73, 127, 1097],[2],1105622070057,41,1098⟩ : Node)) := ticket127.property
theorem checked18 : Closed true (81,(⟨[47, 73, 127, 1097],[1, 1],1105622070057,41,1098⟩ : Node)) := ticket128.property
theorem checked19 : Closed true (81,(⟨[47, 61, 73, 127, 1151],[2],70762836062691,47,1152⟩ : Node)) := ticket129.property
theorem checked20 : Closed true (81,(⟨[47, 61, 73, 127, 1151],[1, 1],70762836062691,47,1152⟩ : Node)) := ticket130.property
theorem checked21 : Closed true (81,(⟨[47, 61, 73, 1523],[3],2211807589227,42,1524⟩ : Node)) := ticket131.property
theorem checked22 : Closed true (81,(⟨[47, 61, 73, 1523],[1, 2],2211807589227,42,1524⟩ : Node)) := ticket132.property
theorem checked23 : Closed true (81,(⟨[47, 61, 73, 1523],[1, 1, 1],2211807589227,42,1524⟩ : Node)) := ticket133.property
theorem checked24 : Closed true (81,(⟨[47, 73, 127, 1951],[4],17697008138679,45,1952⟩ : Node)) := ticket134.property
theorem checked25 : Closed true (81,(⟨[47, 73, 127, 1951],[1, 3],17697008138679,45,1952⟩ : Node)) := ticket135.property
theorem checked26 : Closed true (81,(⟨[47, 73, 127, 1951],[2, 2],17697008138679,45,1952⟩ : Node)) := ticket136.property
theorem checked27 : Closed true (81,(⟨[47, 73, 127, 1951],[1, 1, 2],17697008138679,45,1952⟩ : Node)) := ticket137.property
theorem checked28 : Closed true (81,(⟨[47, 73, 127, 1951],[1, 1, 1, 1],17697008138679,45,1952⟩ : Node)) := ticket138.property
theorem checked29 : Closed true (81,(⟨[47, 61, 73, 127, 2591],[],17699247826859,45,2592⟩ : Node)) := ticket139.property
end PP77MiddleMinima

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := 
  PP77MiddleMinima.uniform ⟨PP77MiddleMinima.checked0,PP77MiddleMinima.checked1,PP77MiddleMinima.checked2,PP77MiddleMinima.checked3,PP77MiddleMinima.checked4,PP77MiddleMinima.checked5,PP77MiddleMinima.checked6,PP77MiddleMinima.checked7,PP77MiddleMinima.checked8,PP77MiddleMinima.checked9,PP77MiddleMinima.checked10,PP77MiddleMinima.checked11,PP77MiddleMinima.checked12,PP77MiddleMinima.checked13,PP77MiddleMinima.checked14,PP77MiddleMinima.checked15,PP77MiddleMinima.checked16,PP77MiddleMinima.checked17,PP77MiddleMinima.checked18,PP77MiddleMinima.checked19,PP77MiddleMinima.checked20,PP77MiddleMinima.checked21,PP77MiddleMinima.checked22,PP77MiddleMinima.checked23,PP77MiddleMinima.checked24,PP77MiddleMinima.checked25,PP77MiddleMinima.checked26,PP77MiddleMinima.checked27,PP77MiddleMinima.checked28,PP77MiddleMinima.checked29⟩
